"""Exact checks for the two-column family. Standard Python 3.10+ only."""
import csv
from collections import Counter
from itertools import combinations
from pathlib import Path
from fractions import Fraction
from math import comb
import sys

def check(a, b):
    n = a + b
    h = 2**n
    # Coordinates scaled by h, so no floating point arithmetic is used.
    pts = [(0 if i < a else h, 2**i) for i in range(n)]
    def sq(i, j):
        x, y = pts[i]
        u, v = pts[j]
        return (x-u)**2 + (y-v)**2
    all_sq = {sq(i,j) for i,j in combinations(range(n),2)}
    assert len(all_sq) == comb(n,2)
    cross = Counter(sq(i,j) for i in range(a) for j in range(a,n))
    bins = {d // h**2 for d in cross}
    assert bins == {1} and len(cross) == a*b
    assert all(d < h**2 for d in all_sq.difference(cross))
    pairs = sum(cross.values())
    energy = sum(c*c for c in cross.values())
    ratio = Fraction(pairs**2,len(bins)*energy)
    assert ratio == a*b
    return [a,b,n,len(all_sq),len(cross),len(bins),pairs**2,energy,ratio]

def main():
    if not __debug__:
        sys.exit("Run with assertions enabled.")
    out = Path(__file__).with_name("column-checks.csv")
    rows = [check(a,n-a) for n in range(2,33) for a in range(1,n)]
    rows += [check(32,32),check(64,64),check(128,128)]
    with out.open("w", encoding="ascii", newline="") as stream:
        w = csv.writer(stream, lineterminator="\n")
        w.writerow(["left","right","n","all_distances","cross_distances","bins",
                    "pairs_squared","exact_energy","required_factor"])
        w.writerows(rows)
    print(f"Passed {len(rows)} exact cases. Largest factor {max(r[-1] for r in rows)}.")
if __name__ == "__main__":
    main()
