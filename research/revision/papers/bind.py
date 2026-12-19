"""Rebuild the collected volume from the twelve papers and Front.pdf. Requires PyMuPDF."""
from pathlib import Path
import sys,fitz
root=Path(__file__).resolve().parent
dst=Path(sys.argv[1]) if len(sys.argv)>1 else root/'Hexagon-Papers.pdf'
titles=['Nine pieces are necessary and sufficient','Minimum side length for nine pieces','The family of counts 3n²','Four additional counts and convex coarsenings','Local cuts and elliptic curves','Restricted cuts at prime counts','Perfect partitions at counts coprime to six','Perimeters and the reality of complex solutions','Strict rank in a frame of 24 pieces','Counting integral shapes with a missing side','A cycle of six junctions','Repeated rectangles in rational tilings']
keys=[str(i).zfill(2) for i in range(1,11)]+['A','B']
out=fitz.open()
toc=[[1,'Perfect partitions of regular hexagons',1],[1,'Contents',2],[1,'Scope and credit',3],[1,'What the certificates establish',4]]
offsets={}
pl=[];extra=[]
with fitz.open(root/'Front.pdf') as f:
 assert len(f)==4
 out.insert_pdf(f,links=False)
pl.append(dict(startpage=0,prefix='',style='r',firstpagenum=1))
for i,(key,title) in enumerate(zip(keys,titles),1):
 file=next(root.glob('%02d-*.pdf'%i))
 with fitz.open(file) as d:
  p=len(out);offsets[key]=p
  print(key, file.name,len(d),'starts',p+1)
  out.insert_pdf(d,links=False)
  pl.append(dict(startpage=p,prefix=key+'–',style='D',firstpagenum=1))
  toc.append([1,key+'   '+title,p+1])
  for level,label,pg in d.get_toc():
   if pg>=1:toc.append([min(level+1,toc[-1][0]+1),label,pg+p])
  for q in d:
   for link in q.get_links():
    r=link['from']
    if link.get('page',-1)>=0:
     to=link.get('to',fitz.Point(0,0))
     extra.append((q.number+p,dict(kind=fitz.LINK_GOTO,from_=r,page=p+link['page'],to=to)))
    elif link.get('uri'):
     extra.append((q.number+p,dict(kind=fitz.LINK_URI,from_=r,uri=link['uri'])))
    else:print('inspect unresolved link',key,q.number+1,link)
out.set_toc(toc,collapse=1)
out.set_page_labels(pl)
for num,L in extra:
 L['from']=L.pop('from_'); out[num].insert_link(L)
hit=[]
for x,y,x2,y2,key,*_ in out[1].get_text('words'):
 if x<90 and key in keys:
  out[1].insert_link({'kind':fitz.LINK_GOTO,'page':offsets[key],'from':fitz.Rect(x-4,y-3,529,y+22),'to':fitz.Point(0,0)})
  hit.append(key)
assert hit==keys,hit
for p in [2,3,*offsets.values()]:
 page=out[p]
 if page.rect.height<790:continue
 link=fitz.Rect(page.rect.width-111,page.rect.height-40,page.rect.width-46,page.rect.height-19)
 page.insert_textbox(link,'CONTENTS',fontname='helv',fontsize=7.3,align=2,color=(.14,.36,.39))
 page.insert_link({'kind':fitz.LINK_GOTO,'page':1,'from':link,'to':fitz.Point(0,0)})
out.set_metadata({'title':'Perfect partitions of regular hexagons on the triangular lattice','subject':'The Sophie Taeuber-Arp problem. Collected research manuscripts and supplements, 17 December 2026.','keywords':'convex polyiamonds, equidissections, triangular lattice, Lean 4, cazzokenny'})
out.save(dst,garbage=4,deflate=True)
with fitz.open(dst) as d:
 links=[l for p in d for l in p.get_links()]
 assert all(0<=l['page']<len(d) for l in links if 'page' in l)
 assert len(d[1].get_links())==12 and len(d)>100
 assert all(p.get_text().strip() for p in d)
 print('Pages',len(d),'links',len(links),'outlines',len(d.get_toc()))
 for i,k in enumerate(keys):
  s=''.join(d[p].get_text() for p in range(offsets[k],offsets[keys[i+1]] if i+1<len(keys) else len(d)))
  for name in ['CazzoKenny','GPT-6.3','GPT-6.2','Sol']:
   if name not in s:print('Inspect',k,name)
