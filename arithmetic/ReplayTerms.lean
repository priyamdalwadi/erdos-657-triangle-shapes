import Lean

/-! Kernel client for a selected slice of a lean4export file.

Only safe definitions, theorems and ordinary inductives can be submitted.
The kernel regenerates constructors and recursors from the inductive types.
No environment is deserialized from a third party. The binary format is
just a compact encoding of expression trees and declaration requests. -/

namespace CheckedTerms
open Lean Elab Command

@[inline] def word (b : ByteArray) (p : Nat) : Nat :=
  b[p]!.toNat + 256 * (b[p+1]!.toNat + 256 * (b[p+2]!.toNat + 256 * b[p+3]!.toNat))

abbrev ReadM := StateRefT Nat CoreM

def takeWord (b : ByteArray) : ReadM Nat := do
  let p ← get
  if p + 4 > b.size then throwError "Unexpected end of proof data"
  set (p+4)
  return word b p

def takeString (b : ByteArray) : ReadM String := do
  let len ← takeWord b
  let pos ← get
  set (pos+len)
  let some s := String.fromUTF8? (b.extract pos (pos+len)) | throwError "Bad string"
  return s

def takeList {α : Type} [Inhabited α] (b : ByteArray) (xs : Array α) : ReadM (List α) := do
  let n ← takeWord b
  let mut acc := []
  for _ in [:n] do acc := xs[← takeWord b]! :: acc
  return acc.reverse

def getNames (b : ByteArray) : ReadM (Array Name) := do
  let n ← takeWord b
  let mut ns := (Array.emptyWithCapacity (n+1)).push Name.anonymous
  for _ in [:n] do
    let p := ns[← takeWord b]!
    let k ← takeWord b
    if k == 0 then ns := ns.push (Name.num p (← takeWord b))
    else ns := ns.push (Name.str p (← takeString b))
  return ns

def getLevels (b : ByteArray) (ns : Array Name) : ReadM (Array Level) := do
  let n ← takeWord b
  let mut ls := (Array.emptyWithCapacity (n+1)).push Level.zero
  for _ in [:n] do
    let k ← takeWord b
    let a ← takeWord b
    match k with
    | 0 => ls := ls.push (mkLevelSucc ls[a]!)
    | 1 => ls := ls.push (mkLevelParam ns[a]!)
    | 2 => ls := ls.push (mkLevelIMax ls[a]! ls[← takeWord b]!)
    | 3 => ls := ls.push (mkLevelMax ls[a]! ls[← takeWord b]!)
    | _ => throwError "Unexpected level code"
  return ls

def getLiterals (b : ByteArray) (ls : Array Level) : ReadM (Array (List Level × String)) := do
  let n ← takeWord b
  let mut xs := Array.emptyWithCapacity n
  for _ in [:n] do
    if (← takeWord b) == 0 then xs := xs.push (← takeList b ls, "")
    else xs := xs.push ([], ← takeString b)
  return xs

def binder (k : Nat) : BinderInfo :=
  match k with
  | 0 => .default
  | 1 => .implicit
  | 2 => .strictImplicit
  | _ => .instImplicit

/-- The input is a topologically ordered DAG. No metavariables, free variables,
macros or syntax parsing are involved. -/
def expressions (b : ByteArray) (p n : Nat) (ns : Array Name) (ls : Array Level)
    (lits : Array (List Level × String)) : Array Expr := Id.run do
  let mut es : Array Expr := Array.emptyWithCapacity n
  for i in [:n] do
    let q := p + 20*i
    let k := word b q
    let x := word b (q+4)
    let y := word b (q+8)
    let z := word b (q+12)
    let w := word b (q+16)
    let e := match k with
      | 1 => mkApp es[x]! es[y]!
      | 2 => mkConst ns[x]! lits[y]!.1
      | 3 => mkBVar x
      | 4 => mkSort ls[x]!
      | 5 => mkLambda ns[z]! (binder w) es[x]! es[y]!
      | 6 => mkForall ns[z]! (binder w) es[x]! es[y]!
      | 7 => mkLet ns[w]! es[x]! es[y]! es[z]! false
      | 8 => mkLet ns[w]! es[x]! es[y]! es[z]! true
      | 9 => mkProj ns[y]! z es[x]!
      | 10 => mkLit (.natVal lits[x]!.2.toNat!)
      | 11 => mkLit (.strVal lits[x]!.2)
      | _ => panic! "unknown expression"
    es := es.push e
  return es

def getDeclaration (b : ByteArray) (ns : Array Name) (es : Array Expr) : ReadM Declaration := do
  match ← takeWord b with
  | 1 =>
    let name := ns[← takeWord b]!
    let levelParams ← takeList b ns
    let type := es[← takeWord b]!
    let value := es[← takeWord b]!
    return .thmDecl { name, levelParams, type, value }
  | 2 =>
    let name := ns[← takeWord b]!
    let levelParams ← takeList b ns
    let type := es[← takeWord b]!
    let value := es[← takeWord b]!
    let hints ← match ← takeWord b with
      | 0 => pure ReducibilityHints.abbrev
      | 1 => pure ReducibilityHints.opaque
      | 2 => pure (ReducibilityHints.regular (← takeWord b).toUInt32)
      | _ => throwError "Bad hint"
    return .defnDecl { name, levelParams, type, value, hints, safety := .safe }
  | 3 =>
    let us ← takeList b ns
    let arity ← takeWord b
    let m ← takeWord b
    let mut ts : Array InductiveType := #[]
    for _ in [:m] do
      let name := ns[← takeWord b]!
      let type := es[← takeWord b]!
      let n ← takeWord b
      let mut cs : Array Constructor := #[]
      for _ in [:n] do
        let cn := ns[← takeWord b]!
        let ct := es[← takeWord b]!
        cs := cs.push { name := cn, type := ct }
      ts := ts.push { name, type, ctors := cs.toList }
    return .inductDecl us arity ts.toList false
  | _ => throwError "Axiom, opaque or unknown declaration rejected"

def loadDeclarations (b : ByteArray) : ReadM Unit := do
  unless (← takeWord b) == 657 && (← takeWord b) == 1 do throwError "Bad file header"
  let ns ← getNames b
  let req ← takeList b ns
  let env ← getEnv
  let absent := req.filter (fun n => !env.contains n)
  if !absent.isEmpty then
    throwError "{absent.length} missing prerequisites, including {absent.take 20}"
  IO.println s!"Found {req.length} dependencies in the imported library"
  (← IO.getStdout).flush
  let ls ← getLevels b ns
  let lits ← getLiterals b ls
  let n ← takeWord b
  let p ← get
  if p + n*20 > b.size then throwError "Truncated input"
  set (p+n*20)
  IO.println s!"Reading {n} expression nodes"
  let es := expressions b p n ns ls lits
  let N ← takeWord b
  for i in [:N] do
    let decl ← getDeclaration b ns es
    if i % 2000 == 0 then
      IO.println s!"Checking declaration {i+1} of {N}"
      (← IO.getStdout).flush
    try
      liftM (Lean.addDecl decl)
    catch e =>
      throwError "Failed at declaration {i+1} {decl.getNames}: {e.toMessageData}"
  unless (← takeWord b) == 765 && (← get) == b.size do throwError "Bad end marker"
  IO.println s!"Kernel checked {N} declarations"

elab "#checkExport " f:str : command => do
  let data ← IO.FS.readBinFile f.getString
  liftCoreM do
    if debug.skipKernelTC.get (← getOptions) then throwError "Kernel checking is required"
    (loadDeclarations data).run' 0

end CheckedTerms
