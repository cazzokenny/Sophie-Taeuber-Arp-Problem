"""Bind the unabridged 39-study collection to its status index and proof supplement.
Run with Python and PyMuPDF. The sole argument is the new PDF destination.
"""
import csv, fitz, re, sys
from collections import defaultdict,Counter
from pathlib import Path

home=Path(__file__).resolve().parent
root=home.parents[1]
papers=root/'companion'
ix=home.parent/'index'
raw=papers/'Hexagon-Studies.pdf'
addition=home/'Hexagon-Addenda-613.pdf'
out=Path(sys.argv[1])
assert out.resolve() not in [raw,addition]
doc=fitz.open(raw)
toc=doc.get_toc()
oldlinks=sum(len(p.get_links()) for p in doc)
assert len(doc)==292
with (ix/'statements.csv').open(encoding='utf-8-sig') as f:
    records=list(csv.DictReader(f))
by=defaultdict(Counter)
start={}
for r in records:
    n=int(r['id'].split('.')[0])
    by[n][r['lean_status']]+=1
    start[n]=int(r['paper_begins'])
names={int(n):s for n,s in re.findall(r'^## (\d+)\s+\[(.*?)\]',(papers/'INDEX.md').read_text(),re.M)}
assert len(by)==len(names)==39 and len(records)==122
for _ in range(2):
    doc.new_page(width=520,height=730)
with fitz.open(addition) as more:
    assert len(more)==8
    doc.insert_pdf(more)
ink=(.06,.18,.24)
muted=(.24,.36,.4)
teal=(.0,.37,.36)
sep=(.76,.83,.82)
brown=(.56,.23,.074)
def text(p,x,y,s,z=10,font='helv',col=ink,align='left'):
    size=fitz.get_text_length(s,fontname=font,fontsize=z)
    x-=size*(1 if align=='right' else .5 if align=='center' else 0)
    assert 0<=x and x+size<=p.rect.width,(s,x,size)
    p.insert_text((x,y),s,fontsize=z,color=col,fontname=font)
    return size

def link(p,x,y,w,h,page):
    p.insert_link({'kind':fitz.LINK_GOTO,'from':fitz.Rect(x,y,x+w,y+h),'page':page-1,'to':fitz.Point(0,0)})

p=doc[0]
text(p,36,282,'PRIVATE RESEARCH DRAFT    /    PARTIAL LEAN VERIFICATION',8,'hebo',brown)
for x,l,z in [(36,'Contents',3),(138,'Proof index',293),(246,'New proofs',295)]:
    text(p,x,303,l+'   /   '+str(z),10,'hebo',teal)
    link(p,x-3,289,93,20,z)
link(p,177,243,112,20,293)
for idx in (0,1):
    p=doc[292+idx]
    text(p,32,32,'HEXAGON STUDIES     /     VERIFICATION RECORD',8.2,'hebo',teal)
    text(p,488,32,'18 DECEMBER 2026',8.2,'hebo',teal,'right')
    p.draw_line((32,41),(488,41),color=teal,width=.6)
    text(p,32,80,'Proof index by study',26,'tiro')
    text(p,488,78,'01 - 20' if idx==0 else '21 - 39',11,'hebo',teal,'right')
    notes=[
      ['The 122 entries include grouped statements. Counts refer to entries in the stated model.',
       'A blank cell denotes zero. Select a study to open it. This index supersedes earlier status notes.',
       'A full match may leave further claims in the text unverified. No external review is claimed.'],
      ['Full means a complete Lean proof in the stated model. Partial covers some implications.',
       'A count requires a supplied classification. Open means no end-to-end match was identified.',
       'The archive records exact statements, dependencies, source positions and separate checks.']
    ][idx]
    for j,line in enumerate(notes):
        assert text(p,32,104+j*14,line,10,'helv',muted)<456
    p.draw_rect((32,148,488,170),color=None,fill=(.93,.96,.95))
    text(p,39,162,'STUDY',8,'hebo',teal)
    for x,name in zip([318,359,402,444,473],['FULL','PARTIAL','COUNT','OPEN','PAGE']):
        text(p,x,162,name,7.6,'hebo',teal,'center')
    for j,n in enumerate(range(1,21) if idx==0 else range(21,40)):
        y=185+20.5*j
        text(p,39,y,'%02d'%n,9.4,'hebo',teal)
        assert text(p,58,y,names[n],10.2,'helv',ink)<242
        for x,key in zip([318,359,402,444],['proved','partial','conditional count','open']):
            if by[n][key]:
                text(p,x,y,str(by[n][key]),9.8,'hebo',teal if key=='proved' else brown,'center')
        text(p,473,y,str(start[n]),9.4,'helv',muted,'center')
        p.draw_line((32,y+6.7),(488,y+6.7),width=.35,color=sep)
        link(p,32,y-13,456,20,start[n])
    if idx:
        y=575
        text(p,39,y,'All 122 indexed entries',10,'hebo')
        for x,z in zip([318,359,402,444],[50,8,2,62]):
            text(p,x,y,str(z),10,'hebo',teal if x==318 else brown,'center')
    text(p,32,606,'SUPPLEMENTARY PROOFS',8.3,'hebo',teal)
    for j,(num,name) in enumerate([(295,'01   Separation inequalities and rational perimeters'),
               (297,'24   Hermitian forms and Euclidean congruence'),
               (299,'14   The position of the connecting segment'),
               (301,'01   Six equal cells force a repeated shape')]):
        y=622+j*17
        text(p,33,y,name,10.3,'hebo',ink)
        text(p,488,y,str(num),10,'hebo',teal,'right')
        link(p,32,y-12,456,17,num)
    p.draw_line((32,685),(488,685),color=teal,width=.55)
    text(p,32,703,'CONTENTS',8.3,'hebo',teal)
    link(p,30,688,76,20,3)
    text(p,124,703,'STUDIES 01 - 20' if idx else 'STUDIES 21 - 39',8.3,'hebo',teal)
    link(p,121,688,110,20,293 if idx else 294)
    text(p,488,703,str(293+idx)+'   /   302',8.3,'hebo',teal,'right')
doc.set_toc(toc+[[1,'Verification record and addenda',293],[2,'Proof index for Studies 01 to 20',293],
    [2,'Proof index for Studies 21 to 39',294],[2,'Study 01   The five-piece obstruction',295],
    [2,'Study 24   Hermitian forms',297],[2,'Study 14   Linked junctions',299],
    [2,'Study 01   The six-piece obstruction',301]])
meta=doc.metadata.copy()
meta.update(title='Hexagon studies | 39 manuscripts and verification addenda',author='CazzoKenny',
    subject='Private research edition, 18 December 2026. Lean verification is partial.',
    producer='WeasyPrint, pdfTeX and PyMuPDF')
doc.set_metadata(meta)
doc.save(out,garbage=3,deflate=True)
doc.close()
with fitz.open(out) as r, fitz.open(raw) as o, fitz.open(addition) as sup:
    assert len(r)==302
    assert sum(len(p.get_links()) for p in r)==oldlinks+4+39+12
    assert len(r.get_toc())==len(toc)+7
    for i in range(292):
        assert o[i].get_text().strip() in r[i].get_text()
        if i:
            assert [(a['kind'],a.get('page'),a.get('uri')) for a in o[i].get_links()]==[(a['kind'],a.get('page'),a.get('uri')) for a in r[i].get_links()]
    for i in range(8):
        assert r[294+i].get_text()==sup[i].get_text()
    for j in (292,293):
        for linkdata in r[j].get_links():
            assert 0<=linkdata['page']<len(r)
    print(len(r),'pages and',len(r.get_toc()),'bookmarks, original text and',oldlinks,'original links compared')
