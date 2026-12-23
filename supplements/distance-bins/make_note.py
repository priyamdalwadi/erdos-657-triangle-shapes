"""Build the three-page research note. Run with ReportLab 4 and Windows fonts."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_CENTER
import os, sys
P = Path(__file__).resolve().parent
fonts=Path(os.environ.get('WINDIR','C:/Windows'))/'Fonts'
for name,file in {'Text':'georgia','Italic':'georgiai','Strong':'georgiab','Sans':'segoeui','Bold':'segoeuib','Math':'seguisym'}.items():
    fm.registerFont(TTFont(name,str(fonts/(file+'.ttf'))))
fm.registerFontFamily('Text',normal='Text',bold='Strong',italic='Italic',boldItalic='Strong')
fm.registerFontFamily('Sans',normal='Sans',bold='Bold',italic='Sans',boldItalic='Bold')
W,H=612,792
edge=51
L=W-2*edge
ink='#152D3F'
dim='#486071'
sea='#006F6A'
rust='#AA461D'
pale='#EAF5F2'
rule='#C5D7D7'
base='https://github.com/priyamdalwadi/erdos-657-triangle-shapes'
commit='1434f59eb8f4ff2492111c498ed24c6c45ec163c'
url=base+'/blob/'+commit+'/'
dest=Path(sys.argv[1]) if len(sys.argv)>1 else P/'distance-bins.pdf'
dest.parent.mkdir(parents=True,exist_ok=True)
c=canvas.Canvas(str(dest),pagesize=(W,H),invariant=1)
c.setTitle('When distances share a bin | A sharp local comparison bound')
c.setAuthor('Erdős 657 project')
c.setSubject('Local comparison with exact distance labels and coarsened observations. Working draft for review.')
def tx(x,y,s,f='Sans',z=10,col=ink,align='left'):
    assert not [ch for ch in s if ord(ch) not in fm.getFont(f).face.charWidths], (s,f)
    c.setFillColor(HexColor(col));c.setFont(f,z)
    w=fm.stringWidth(s,f,z)
    x=x-({'left':0,'right':w,'center':w/2}[align])
    assert x>4 and x+w<W-4,(s,x,w)
    c.drawString(x,H-y,s)
def line(x,y,u,v,col=rule,w=.65):
    c.setLineWidth(w);c.setStrokeColor(HexColor(col));c.line(x,H-y,u,H-v)
def box(x,y,w,h,col=pale):
    c.setFillColor(HexColor(col));c.rect(x,H-y-h,w,h,fill=1,stroke=0)
def paragraph(y,s,x=edge,w=L,f='Text',z=11,lead=16,col=ink,center=False):
    p=Paragraph(s,ParagraphStyle('p',fontName=f,fontSize=z,leading=lead,textColor=HexColor(col),alignment=TA_CENTER if center else 0,splitLongWords=False))
    _,h=p.wrap(w,800)
    p.drawOn(c,x,H-y-h)
    return y+h
def equ(y,s,h=39):
    box(edge,y,L,h);box(edge,y,2.5,h,sea)
    paragraph(y+(h-20)/2-1,s,x=edge+4,w=L-8,f='Text',z=14.2,lead=20,center=True)
    return y+h
def jump(x,y,s,link):
    tx(x,y,s,'Bold',9.4,sea)
    w=fm.stringWidth(s,'Bold',9.4)
    c.linkURL(link,(x,H-y-3,x+w,H-y+12),relative=0,thickness=0)
    line(x,y+2,x+w,y+2,sea,.4)
def title(k,txt):
    c.bookmarkPage('p'+str(k));c.addOutlineEntry(txt,'p'+str(k),0)
    tx(edge,36,'ERDŐS 657     /     DISCRETE GEOMETRY','Bold',9,sea)
    tx(W-edge,36,'RESEARCH NOTE     /     FOR REVIEW','Bold',9,dim,'right')
    line(edge,47,W-edge,47)
    tx(edge,88,txt,'Strong',25,ink)
    line(edge,741,W-edge,741)
    tx(edge,760,'Chapter 19   /   Local comparisons','Sans',9.3,dim)
    tx(W-edge,760,'22 December 2026      /      '+str(k)+' of 3','Bold',9.3,dim,'right')
def sub(y,s):
    tx(edge,y+14,s,'Bold',13.4,sea)
    return y+22
def close(k,y):
    print('page',k,'last row',y)
    c.showPage()

title(1,'When distances share a bin')
tx(edge,112,'A sharp bound for counting equal distances after rounding','Sans',11,dim)
y=paragraph(134,'How much accuracy is lost when a count of distinct distances is replaced by a count of occupied bins? If comparisons still require exact equality, the sharp uniform correction is the mean number of distinct distances per occupied bin.',f='Sans',z=13.3,lead=18.2)
y=sub(y+15,'1    Two counts from the same pairs')
y=paragraph(y,'Take two disjoint, nonempty groups of points A and B. Count each ordered pair from A to B once. For each distinct distance <i>d</i> across the groups, write <i>e</i><sub>d</sub> for its frequency. Let <i>s</i> be the number of these distances and <i>b</i> the number of bins they occupy under a map <i>f</i>.')
y=equ(y+11,'<i>E</i> = ∑ <i>e</i><sub>d</sub> &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp; <i>Q</i> = ∑ <i>e</i><sub>d</sub><super>2</super> &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp; <i>R</i> = <i>s</i> / <i>b</i>')
y=paragraph(y+9,'Here <i>E</i> counts edges. The energy <i>Q</i> counts ordered pairs of edges of exactly the same length, including each edge paired with itself. Each sum runs over the original distances.')
y=sub(y+12,'2    The sharp uniform factor')
y=paragraph(y,'<b>Proposition.</b> For a fixed nonempty set of distance labels and a fixed bin map, the least constant <i>c</i> such that <i>E</i>² ≤ <i>c b Q</i> for every positive integer frequency vector is <i>R</i>.')
y=paragraph(y+9,'<i>Proof.</i> Cauchy-Schwarz gives <i>E</i>² ≤ <i>s Q</i> = <i>R b Q</i>. Taking every frequency equal to one forces <i>s</i>² ≤ <i>c b s</i>, hence <i>c</i> ≥ <i>R</i>. The amount of slack has a direct expression, obtained by expanding the squares over ordered pairs of labels <i>d</i> and <i>t</i>.')
y=equ(y+9,'2 (<i>s Q</i> − <i>E</i>²) = ∑<sub>d,t</sub> (<i>e</i><sub>d</sub> − <i>e</i><sub>t</sub>)²')
y=paragraph(y+10,'Equality holds precisely when all frequencies agree. A cap of <i>m</i> labels in every bin gives <i>R</i> ≤ <i>m</i>. The average can be smaller. For one observed frequency vector the required factor is just <i>E</i>² / (<i>b Q</i>).')
y=sub(y+12,'3    What changes if matches also use bins?')
y=paragraph(y,'If edges in a bin are pooled first, applying Cauchy-Schwarz to the <i>b</i> bin totals gives coefficient one with the sum of squared bin totals. That energy includes pairs of different lengths. Chapter 19 uses exact matches, so those extra pairs would change the quantity being bounded.')
y=paragraph(y+9,'<b>Example.</b> Between the vertical sides of a rectangle of width 4 and height 3, lengths 4 and 5 each occur twice. A single shared bin gives <i>E</i> = 4 and exact energy <i>Q</i> = 8, so the factor is 2. Pooling the edges first raises the energy to 16 and counts eight additional comparisons.',f='Sans',z=10.5,lead=14,col=dim)
close(1,y)

title(2,'A planar example attaining equality')
y=paragraph(107,'The loss can grow quadratically in the number of points, even for rational coordinates with every pairwise distance distinct. Here is a family using just two vertical lines.',f='Sans',z=13.2,lead=18)
y=sub(y+12,'4    Two columns of dyadic heights')
y=paragraph(y,'Choose positive integers <i>a</i> and <i>r</i>. Write <i>n</i> = <i>a</i> + <i>r</i> and <i>H</i> = 2<super>n</super>. Index the points from 0 to <i>n</i> − 1. Point <i>i</i> has height 2<super>i</super> / <i>H</i>. Put the first <i>a</i> points on the line <i>x</i> = 0 and the remaining <i>r</i> points on <i>x</i> = 1. The bin for length <i>d</i> is the integer part of <i>d</i>².')
t=y+12
box(edge,t,L,169,'#F1F6F6')
tx(edge+14,t+19,'TWO POINTS PER COLUMN','Bold',8.8,dim)
x1,x2=edge+45,edge+249
h=t+143
line(x1,h-110,x1,h,rule,.7)
line(x2,h-110,x2,h,rule,.7)
for i in (0,1):
    for j in (2,3):
        line(x1,h-204*2**i/16,x2,h-204*2**j/16,'#4A8D99' if j==3 else '#93AAB3',1.2)
for i in range(4):
    x=x1 if i<2 else x2
    v=h-204*2**i/16
    c.setFillColor(HexColor(sea if i<2 else rust));c.circle(x,H-v,3.5,stroke=0,fill=1)
    tx(x+(-8 if i<2 else 8),v+2.6,['1/16','1/8','1/4','1/2'][i],'Bold',8.7,ink,'right' if i<2 else 'left')
tx(x1,t+158,'A','Bold',10,sea,'center')
tx(x2,t+158,'B','Bold',10,rust,'center')
line(353,t+14,353,t+155,rule)
tx(372,t+19,'HEIGHT GAP','Bold',8.8,dim)
tx(542,t+19,'SQUARED LENGTH','Bold',8.8,dim,'right')
for j,num in enumerate([2,3,6,7]):
    q=t+42+j*23
    tx(375,q,str(num)+' / 16','Text',10.3)
    tx(539,q,str(256+num*num)+' / 256','Text',10.3,ink,'right')
    line(372,q+6,544,q+6)
tx(372,t+145,'4 exact lengths, 1 bin','Bold',10.4,sea)
y=paragraph(t+177,'<b>Figure 1.</b> All four cross-column squared lengths lie in [1, 2). They give <i>E</i> = <i>Q</i> = 4. Replacing the four labels by a single bin with coefficient one would give the false inequality 16 ≤ 4.',f='Sans',z=10.1,lead=13.5,col=dim)
y=sub(y+12,'5    Why it works for every size')
y=paragraph(y,'Take <i>i</i> &lt; <i>j</i>. In units of 1 / <i>H</i>, the vertical gap is <i>g</i> = 2<super>j</super> − 2<super>i</super>. Since 2<super>j−1</super> ≤ <i>g</i> &lt; 2<super>j</super>, the gap determines <i>j</i> and then <i>i</i>. Thus different pairs have different vertical gaps.')
y=paragraph(y+8,'Within a column the squared length is (<i>g</i> / <i>H</i>)² &lt; 1. Across the columns it is 1 + (<i>g</i> / <i>H</i>)², in [1, 2). These disjoint ranges and the uniqueness of the gaps prove that all distances are distinct. In particular the configuration has no isosceles triangle, even among collinear triples.')
y=paragraph(y+8,'There are <i>ar</i> cross-column labels, each occurring once in the chosen direction. They share a single bin. The exact loss factor is therefore <i>ar</i>. Choosing columns as equal in size as possible gives the integer part of <i>n</i>² / 4, the largest possible factor for two disjoint groups on <i>n</i> points.')
y=paragraph(y+8,'Indeed, the loss is at most the number of labels, which is at most the product of the two group sizes. Their sum is at most <i>n</i>, so their product is at most <i>n</i>² / 4.')
close(2,y)

title(3,'Passing to a limit')
y=paragraph(107,'Chapter 19 counts the original distance labels before it takes a limit. If a computation retains only occupied bins, an additional estimate controls what was lost.',f='Sans',z=13.1,lead=18)
y=sub(y+11,'6    A sufficient local condition')
y=paragraph(y,'Let <i>n</i> tend to infinity along a sequence of configurations. Fix a closed set <i>F</i> on the real line. Assume that for all sufficiently large <i>n</i>, every distance between the two groups maps into <i>F</i>. Compare two measures.')
y=paragraph(y+8,'<b>λ<sub>n</sub></b> assigns mass 1 / <i>n</i> at the displayed value of each distinct original distance in the full set. If several distances map to the same value, their masses add.')
y=paragraph(y+8,'<b>ν<sub>n</sub></b> assigns mass 1 / <i>n</i> once per distinct displayed value in the full set.')
y=paragraph(y+8,'Suppose <i>E</i> / <i>n</i>² tends to <i>p</i>, <i>Q</i> / <i>n</i>³ tends to <i>q</i> and the finite measures ν<sub>n</sub> converge weakly to ν. For some fixed <i>M</i> ≥ 0 and errors δ<sub>n</sub> tending to zero, suppose eventually')
y=equ(y+8,'λ<sub>n</sub>(<i>F</i>) ≤ <i>M</i> ν<sub>n</sub>(<i>F</i>) + δ<sub>n</sub>.')
y=paragraph(y+8,'<b>Conclusion.</b> Then <i>p</i>² ≤ <i>M</i> ν(<i>F</i>) <i>q</i>. Indeed, the number of cross-group labels is at most <i>n</i> λ<sub>n</sub>(<i>F</i>). The finite inequality from page 1 gives')
y=equ(y+8,'(<i>E</i> / <i>n</i>²)² ≤ λ<sub>n</sub>(<i>F</i>) (<i>Q</i> / <i>n</i>³) ≤ (<i>M</i> ν<sub>n</sub>(<i>F</i>) + δ<sub>n</sub>) (<i>Q</i> / <i>n</i>³).')
y=paragraph(y+8,'For every ε &gt; 0, the closed-set bound for weak convergence gives ν<sub>n</sub>(<i>F</i>) ≤ ν(<i>F</i>) + ε eventually. Use this bound on the right, pass to the limit, then let ε decrease to zero. No assumption about the mass of the boundary of <i>F</i> is needed.')
y=sub(y+10,'7    Scope and verification')
y=paragraph(y,'For the identity map the two measures agree. More generally, a cap of <i>M</i> original labels per value in <i>F</i> suffices with zero error. The two-column example has quadratically many distinct distances, so it cannot settle either open step in the proposed alternative proof of Erdős 657.')
y=paragraph(y+8,'Lean 4.34.1 checked the finite coefficient, the limit implication and the integer gap and squared-distance calculations. The geometric interpretation and extremal argument are given in prose. A separate exact integer program checked 499 configurations, including every positive split for 2 ≤ <i>n</i> ≤ 32 and equal splits for <i>n</i> = 64, 128 and 256.',f='Sans',z=10.4,lead=14,col=dim)
y+=22
jump(edge,y,'Chapter 19, §5',url+'main.tex#L2211-L2232')
jump(151,y,'Correction note',url+'CORRECTIONS.md')
jump(256,y,'Local comparison in Lean',url+'formal/Erdos657/LocalComparison.lean')
jump(407,y,'Project record',base+'/tree/'+commit)
jump(505,y,'CC BY 4.0','https://creativecommons.org/licenses/by/4.0/')
close(3,y+3)
c.save()
