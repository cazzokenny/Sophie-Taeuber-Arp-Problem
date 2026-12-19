"""Cross-check the saved proof index with the shipped manuscripts and transcripts.
This checks metadata. The mathematical interpretation requires separate review.
Run verification/verify.sh for a new kernel replay and the independent calculations.
"""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
import csv, re
from collections import Counter

root = Path(__file__).resolve().parent
from restore_data import assemble
assemble()
v = root / "verification"
ix = v / "index"

def read(name):
    with (ix / name).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))

def require(condition, description):
    if not condition:
        raise ValueError(description)

def check_hash(path, digest):
    require(sha256(path.read_bytes()).hexdigest() == digest, str(path))

for r in read("edition.csv"):
    check_hash(root / r["source"], r["sha256"])
items = read("statements.csv")
scope = {r["id"]: r["lean_status"] for r in items}
require(len(items) == len(scope) == 122, "Statement count or duplicate")
require({int(k.split('.')[0]) for k in scope} == set(range(1,40)), "Study numbers")
require(Counter(scope.values()) == {"partial":34, "conditional count":1, "proved":87}, "Status totals")
for r in items:
    paper = root / r["tex_file"]
    require(1 <= int(r["line"]) <= len(paper.read_text().splitlines()), r["id"])
print("Paper hashes and references checked.", dict(Counter(scope.values())))

references = read("declarations.csv")
names = [r["declaration"] for r in references]
lines = (ix / "Claims.lean").read_text().splitlines()
require({r["study_item"] for r in references} == {n for n in scope if scope[n] != "open"}, "Statement coverage")
for r in references:
    n = r["declaration"]
    i = int(r["line_of_check"])-1
    require(scope[r["study_item"]] == r["status"], r["study_item"])
    require(lines[i:i+2] == ["#check "+n,"#print axioms "+n], n)
report = (ix / "Claims.txt").read_text()
require(names == re.findall(r"^'(.+?)' (?:depends on axioms|does not depend on any axioms)", report, re.M), "Axiom reports")
axioms = {a for g in re.findall(r'depends on axioms: \[(.*?)\]', report) for a in g.split(', ')}
require(axioms == {"propext", "Classical.choice", "Quot.sound"}, "Unexpected dependencies")
require(all(w not in report for w in ("sorryAx","leanTrustCompiler","native_decide","error:")), "Suspicious transcript")
print(len(names), "references,",len(set(names)),"distinct declarations.", sorted(axioms))

modules = read("replay.csv")
sources = {str(f.relative_to(v/"src").with_suffix("")).replace("/","."):f
           for d in ["Poly","Plus"] for f in (v/"src"/d).rglob("*.lean")}
require(len(modules) == len(sources) == 2602 and set(sources) == {r["module"] for r in modules}, "Source set")
text = (v/"logs/replay69.log").read_text().splitlines()
for r in modules:
    name = r["module"]
    check_hash(sources[name], r["source_sha256"])
    require(r["replay_evidence"] == "replay69" and "replaying "+name in text and text.count("Passed "+name)==1, name)
scripts = re.findall(r'^python3 -B (audit/[\w]+\.py)$', (v/"verify.sh").read_text(), re.M)
passed = re.findall(r'^Passed (audit/[\w]+\.py)$', (v/"logs/recheck69.log").read_text(), re.M)
require(len(scripts)==48 and sorted(scripts)==sorted(passed), "Audit script inventory")
print(len(modules), "module replay records,",len(scripts),"audit records. Transcript consistency checks passed.")

require(len(names)==4109 and len(set(names))==3711, "Claim inventory")
require([(r['id'],name) for r in items for name in r['declaration'].split(', ') if name] ==
        [(r['study_item'],r['declaration']) for r in references], "Crosswalk")
require(len(read('papers-zh.csv'))==39, "Reading index")
require(all(scope[i]=='proved' for i in ('04.02','04.08','05.18','05.08','05.09','09.01','05.03','05.04','05.05','05.06','05.07','05.10','08.01','08.02','11.03','11.04','15.02','15.03','04.06','04.07','05.15','05.16','05.17','05.13','10.01','10.02','19.01','19.02','19.03','20.01','25.01','35.01')) and all(scope[f'20.0{i}']=='proved' for i in range(2,6)) and all(scope[k]=='partial' for k in ['15.01','08.05','16.02','16.03','17.02','36.01','37.01','11.01','11.02','16.01','17.01','02.01']) and scope['01.01']=='partial', "Key scope boundaries")
for file in [root/'SHA256SUMS',v/'SHA256SUMS']:
    for row in file.read_text().splitlines():
        h,path=row.split('  ',1)
        check_hash(file.parent/path,h)
    print('Validated', file.relative_to(root))
scan=(v/"logs/axioms69.log").read_text().splitlines()
entries=[line.split() for line in scan[:-4]]
require(len(entries)==2604 and {name for name,_,_ in entries}==set(sources)|{'Poly','Plus'}, "Full module dependency coverage")
require(all(int(c)>=int(t) for _,c,t in entries), "Module entry counts")
require(sum(int(c) for _,c,_ in entries)==143173 and sum(int(t) for _,_,t in entries)==107976, "Kernel environment entry counts")
for line in scan[-2:]:
    require(set(line.split("#[")[1][:-1].split(", "))==axioms, "Full dependency set")
release=read("release-zh.csv")
todo=read("outstanding-zh.csv")
require(len(todo)==35 and len(release)==39, "Work lists")
require([r["编号"] for r in todo]==[k for k,vv in scope.items() if vv!="proved"],"Outstanding set and order")
require(Counter(r['索引范围'] for r in release)=={'全部匹配':16,'部分匹配':12,'尚无整条匹配':11}, "Study totals")
for row in todo:
    s=next(r for r in items if r['id']==row['编号'])
    require((row['原稿'],row['行号'],row['原文'],row['已有声明'])==
            (s['tex_file'],s['line'],s['source_statement'],s['declaration']), s['id'])
    require(bool(row['该条补证重点']), s['id'])
for row in release:
    rs=[r for r in items if r['id'][:2]==row['篇号']]
    c=Counter(r['lean_status'] for r in rs)
    require([int(row[k]) for k in ('条目总数','完整','部分','条件计数','未匹配')]==
            [len(rs),c['proved'],c['partial'],c['conditional count'],c['open']],row['篇号'])
    require(row['待补编号']==' / '.join(r['id'] for r in rs if r['lean_status']!='proved'), row['篇号'])
print("Verified 39 study records and 35 unfinished items.")

expected_new=set('''Plus.StepArmAngles
Plus.StepArmBars
Plus.StepArmBisection
Plus.StepArmBoard
Plus.StepArmCenter
Plus.StepArmChildren
Plus.StepArmDiagonal
Plus.StepArmDivide
Plus.StepArmExtra
Plus.StepArmForkCut
Plus.StepArmForkWidth
Plus.StepArmFour
Plus.StepArmJunction
Plus.StepArmLow
Plus.StepArmNetwork
Plus.StepArmRepeat
Plus.StepArmResult
Plus.StepArmSize
Plus.StepArmSlant
Plus.StepArmSlope
Plus.StepArmThree
Plus.StepArmTransfer
Plus.StepArmTrim
Plus.StepArmTrio
Plus.StepArmUpper
'''.split())
second=(v/'logs/second63.log').read_text().splitlines()
require(len(expected_new)==25 and expected_new.issubset(sources), 'Additional modules')
require(len(second)==2*len(expected_new)+1 and second[-1]=='Passed both roots, the axiom census and the claim checks.', 'Second build summary')
require({l.split()[1] for l in second[:-1:2]}==expected_new, 'Second build inventory')
for n in expected_new:
    i=second.index('replaying '+n)
    require(second[i+1]=='Passed '+n,n)
print('Checked the second replay of all 25 additions.')
# Preserve the original replay transcript. Byline edits change document digests.
with (root / 'publication-checksums.csv').open(newline='') as table:
    public_docs = {r['path']:(r['recorded_sha256'],r['public_sha256']) for r in csv.DictReader(table)}
for line in (v/'logs/session106.log').read_text().split('SHA-256 for cross-checks')[1].strip().splitlines():
    h,path=line.split('  ',1)
    if path in public_docs:
        saved, published = public_docs.pop(path)
        require(saved == h and saved != published, 'Publication record for '+path)
        require(Path(path).suffix in {'.tex','.pdf','.md'} or path in {'index/edition.csv','index/sites.csv','addenda/reader.py'}, 'Unexpected publication change '+path)
        check_hash(v/path,published)
    else:
        check_hash(v/path,h)
require(not public_docs, 'Extra publication records')
for name in ['Arm05.study04','Arm05.study05','Arm05.noElevenY','Arm05.Rigid.noSlant','Arm05.noFork','Frame09.verified','Frame09.minimalRank','Frame09.Marked.connected','Sel05.selmerExact','Sel05.chartAtEight','Sel05.Torsor.sameClass','Sel05.localPoint','Sel05.bijective','Curve05.associative','Curve05.rankGaps','Curve05.rankDense','Curve05.minFormula','Curve05.quotientBound','Curve05.exactFour','Curve05.fullTorsion','Local05.localTable','Local05.allPrimes','Local05.descentOrder','Local05.solubleIff','Local05.conditionalChart','Local05.explicitChart','Guill05.examples','Guill05.iffThree','Gap47.noncongruent','Gap47.threeExamples','Curve05.noRepeat','Curve05.fourPoints','Density05.density','Density05.sameMinimum','Gaps05.allCells','Gaps05.obstruction','Entries05.hexChart','Perim08.Diagram.dimension','Perim08.Atlas.isometry','Perim08.Atlas.realAndSimple','Cut08.Fits.cut','Count15.criterion','Count15.firstY','Boundary36.Resolved.weighted','Exchange37.QuotientData.integerWitness','Narrow.narrow','Narrow.theoremC','Narrow.eightScales','Cycle11.construct','Cycle11.allFans','Lattice15.actual139','Lattice15.almost','Strip.sharp','Strip.zeroCase','Net45.components','Net45.graphList','Net45.sharpened','Net45.onlyCycle','Net45.smallPrimeCases','Net45.limitFive','Net45.tenToThirteen','Net45.seventeen','Rows35.allPentagons','Rows35.pentagonRows','Rows35.resolution','Rows35.fromGrid','Rows35.cubic','Shapes10.missing','Shapes10.corollary','Transfer19.rational24','Transfer19.instantiated','Transfer19.perfectLayouts','Border19.separation','Border19.copiesP','Border19.chainBoundP','Pinned19.criterionP','Transfer19.transferP','Transfer19.mondrian','Cut20.theoremBGrid','Fit20.theoremC','Fit20.theoremD','Fit20.theoremDP','Mate20.theoremE','Mate20.sectionFifteen']:
    require(name in names, 'Missing target '+name)
for file in [root/'SHA256SUMS',v/'SHA256SUMS']:
    entries=[r.split('  ',1)[1] for r in file.read_text().splitlines()]
    require(len(set(entries))==len(entries), 'Manifest duplicate')
    for file_path in file.parent.rglob('*'):
        if not file_path.is_file() or file_path==file:continue
        rel=file_path.relative_to(file.parent)
        if '.lake' in rel.parts or '__pycache__' in rel.parts:continue
        if rel.suffix in {'.olean','.ilean','.pyc'}:continue
        require(rel.as_posix() in entries, f'Untracked file {rel}')
print('Release manifests cover all source files.')

for row in read("outstanding-zh.csv"):
    r=next(a for a in items if a["id"] == row["编号"])
    require(r['audit_scope']==row['核验边界'], 'Scope mismatch '+r["id"])
transcript=(v/'logs/recheck69.log').read_text()
require('1112 core polygons' in transcript and '1692338 17057310915913135760424 164 21 1692317' in transcript, 'Sector run summary')
require(transcript.count('paths 32 positions 32871648 conditions 197229888')==2, 'Path count')
require('47 primes through 1800637 survivors 0' in transcript and '51 primes through 2250923 survivors 0' in transcript, 'Residual scan')
require('15840 individual residue tests' in transcript, 'Differential residue test')
require('Exact isometries 13. All 4083 unordered cuts satisfy the rank formula.' in transcript, 'Rank examples')
print('Verified both residue ranges, the cut calculations and scope entries.')

require('32 normalized entries checked' in transcript and '256 quadruples before the linear tests and 0 after' in transcript and 'Six exact polygon checks passed.' in transcript,'Study 05 computation')
print('Verified the descent audit and six polygon records.')

require('24576 local comparisons agreed.' in transcript and '24000 rational associativity checks' in transcript and 'in 240 cases.' in transcript,'Two-covering computations')
require(sum(sources[key].read_bytes().count(b'\n') for key in expected_new)==1754,'Added source lines')
require(sum(path.read_bytes().count(b'\n') for path in sources.values())==311303,'Non-root source lines')
require(sum((v/'src'/f).read_bytes().count(b'\n') for f in ['Plus.lean','Poly.lean'])==555,'Root sizes')
print('Confirmed the order and scope records, both charts and rational group checks.')

require('12870 finite fibres' in transcript and '10440 finite halves' in transcript and
        '50 changing-corner tests' in transcript and '300 gcd bounds verified' in transcript,'New finite checks')
print('Verified finite fibres, translations, corner and integral data.')

require('11 boxes, 44 oriented full-Y weight tests and 4 trapezoid splits checked.' in transcript and 'Positive control for full Y' in transcript,'Arm tests')
prior=(v/'logs/second62.log').read_text().splitlines()
earlier={name for name in sources if name.startswith(('Plus.StepSel','Plus.StepViz'))}
require(len(earlier)==90 and len(prior)==181 and prior[-1]==second[-1], 'Previous build totals')
require(sorted(prior[:-1:2])==sorted('replaying '+name for name in earlier) and sorted(prior[1:-1:2])==sorted('Passed '+name for name in earlier),'Previous build inventory')
require(sum(sources[k].read_bytes().count(b'\n') for k in earlier|expected_new)==7882,'Cumulative source additions')
require(sum(len(re.findall(r'^(?:.*\] )?theorem ',sources[k].read_text(),re.M)) for k in earlier|expected_new)==582,'Theorem headers')
print('Verified the arm calculations and both supplementary builds covering all 115 additions.')

# Source-to-record cross-checks for the 1417-module release.
old63={s[10:] for s in (v/'logs/replay63.log').read_text().splitlines() if s.startswith('replaying ')}
old64={s[10:] for s in (v/'logs/replay64.log').read_text().splitlines() if s.startswith('replaying ')}
added64=old64-old63
require(len(old64)==1417 and old63<=old64<=set(sources),'Previous inventories')
require(len(old63)==1185 and old63.issubset(sources) and len(added64)==232,'Addition inventory')
require(text==[prefix+row['module'] for row in modules for prefix in ('replaying ','Passed ')], 'Full kernel replay order')
parts=['Quad','Quint','Ten','Pan','Narrow','Path']
count={p:sum(k.startswith('Plus.Step'+p) for k in added64) for p in parts}
require(count==dict(zip(parts,[11,99,4,104,6,8])), 'Module families')
build=(v/'logs/second64.log').read_text().splitlines()
require(build[-3:]==['Matched Roots','Matched AuditAll','Matched Claims'], 'Second verification')
rebuilt=[line.split() for line in build[:-3]]
require(len(rebuilt)==233 and {k for _,k,_ in rebuilt}==added64|{'Plus'}, 'Second source coverage')
for act,k,h in rebuilt:
    require(act=='Rebuilt',act)
    if k=='Plus':
        previous=(v/'src'/'Plus.lean').read_bytes().removesuffix(b'import Plus.Work69Final\n').removesuffix(b'import Plus.Step68Final\n').removesuffix(b'import Plus.More67Finish\n').removesuffix(b'import Plus.Gate66Result\n').removesuffix(b'import Plus.Ring65Finite\n')
        require(sha256(previous).hexdigest()==h,'Original Plus hash')
    else:
        check_hash(sources[k],h)
require(sum(sources[k].read_bytes().count(b'\n') for k in added64)==57022,'Source additions')
require(sum(len(re.findall(r'^(pan|quint)_node ',sources[k].read_text(),re.M)) for k in added64)==3278,'Branch nodes')
require(len((v/'logs/roots64.log').read_bytes())==0,'Root replay output')
for name in ['Quad05.noLink','Quad05.noThirteenY','Quint05.noBox','Quint05.noSeventeenY',
             'Ten04.noTenY','Pan04.noTenChord','Narrow04.atLeastFive','Narrow04.elevenBound',
             'Narrow04.onlyRings','Path04.noTrioTen','Path04.cycleOnly','Path04.excess']:
    require(name in names, 'New proof target '+name)
require(all('Path04.cycleOnly' in next(r['declaration'] for r in items if r['id']==k)
            for k in ('04.02','04.08','05.18')), 'Cycle crosswalk')
expected=[
(17,472392,13122,267822,434,184410,29,1200,201,5838),
(10,314928,8748,163188,387,135360,2,48,219,7584)]
for k,total,cycle,cut,n1,w,n2,e,n3,a in expected:
    require(total==cycle+cut+w+e+a,'Arithmetic of coverage')
    lines=[f'k {k} assignments {total} directed cycles {cycle} then cuts {cut}',
           f'wall {n1} certificates, removing {w}',f'rigid {n2} certificates, removing {e}',
           f'algebraic {n3} certificates, removing {a}','Uncovered assignments 0']
    require('\n'.join(lines) in transcript,'Trace of the five-tile cover')
require('116 two-weight fragments, 0 four-weight paths.' in transcript and
        'two paths, one witness (0, -1, 1, 0, 4, 3, 3, 4, 10)' in transcript,'Weighted path audit')
print('Confirmed the second compilation of all 232 previous additions and the 1417 Plus root.')
print('Checked the records for 787320 direction assignments and both path tests.')

# Four-cycle reduction and exact arithmetic records.
old65={s[10:] for s in (v/'logs/replay65.log').read_text().splitlines() if s.startswith('replaying ')}
added65=old65-old64
require(len(added65)==83 and sum(t.startswith('Plus.Weave') for t in added65)==11 and
        sum(t.startswith('Plus.Ring65') for t in added65)==72, 'Cycle modules')
require(sum(sources[k].read_bytes().count(b'\n') for k in added65)==5245,'Cycle source sizes')
require((v/'logs/roots65.log').read_bytes()==b'','1500 root checks')
again=(v/'logs/second65.log').read_text().splitlines()
require(again[-3:]==['Matched Roots','Matched AuditAll','Matched Claims'],'Second transcripts')
require(len(again)==87 and {a.split()[1] for a in again[:-3]}==added65|{'Plus'},'1500 second build')
for row in again[:-3]:
    act,k,digest=row.split()
    require(act=='Rebuilt',row)
    if k=='Plus':
        original=(v/'src'/'Plus.lean').read_bytes().removesuffix(b'import Plus.Work69Final\n').removesuffix(b'import Plus.Step68Final\n').removesuffix(b'import Plus.More67Finish\n').removesuffix(b'import Plus.Gate66Result\n')
        require(sha256(original).hexdigest()==digest,'1500 Plus hash')
    else:check_hash(sources[k],digest)
for n in ['Weave.atlas','Weave.drawing','Weave.unframed','Weave.countOfAtlas','Weave.Count.unique',
          'Weave.excess','Weave.eleven','Weave.fromGrid','Weave.primeCycle','Ring65.layouts','Ring65.reduction',
          'Ring65.twentyOne','Ring65.rationalSieve','Ring65.residualVolume','Ring65.survivors','Ring65.rejected',
          'Ring65.tableTotal','Ring65.tableUnique','Ring65.finiteReduction']:
    require(n in names, 'Missing target '+n)
for k in ['04.02','04.08','05.18']:
    r=next(r for r in items if r['id']==k)
    require(scope[k]=='proved' and 'Ring65.finiteReduction' in r['declaration'] and 'Covered' in r['audit_scope'],k)
import math
from fractions import Fraction as Q
data=list(csv.DictReader((v/'audit/ring_candidates.csv').open()))
grid=(v/'logs/grid65.log').read_text()
require('Positive controls recovered in all 81 sign cases.' in grid and
        '21 point interpolation check passed on every projection.' in grid and
        'All 21 records match the Lean candidate literals.' in grid and
        'All 21 records match the Lean candidate literals.' in transcript,'Grid and candidate checks')
require(len(data)==21 and len({tuple(r.values()) for r in data})==21,'Candidate multiplicity')
left=volume=0
for k,c,hits,rows,inside in [(10,64,162,13,4),(11,64,90,0,0),(13,65,192,3,0),(17,64,616,5,0)]:
    w=math.comb(k-1,4)
    left+=w*c
    volume+=81*w
    here=[r for r in data if int(r['k'])==k]
    require(len(here)==rows and sum(int(r['inside']) for r in here)==inside,'Rows by index')
    expected=f'k = {k} systems, heights, back substitutions, in range: {81*w} {hits} {rows} {inside}'
    require(expected in grid and expected in transcript,'Numeric records')
require((volume,left,volume-left)==(214731,170159,44572),'System count')
for r in data:
    vals=[int(r[t]) for t in ['center','bottom','right','top','left']]
    require(min(vals)>0 and sum(vals)==int(r['k']),'Weights')
    a,b,c,d=map(Q,[r[t] for t in 'abcd'])
    require(0<d-b==Q(r['height'])<2,'Height')
    u=c+(d-b if r['layout'].startswith('T') else 0)
    inside=a<c and b<d and -1<a and u<1 and -1<b and d<1 and -1<a+b and c+d<1
    require(int(inside)==int(r['inside']),'Strict geometry')
    args=dict(P1=(a,b,c,d),P2=(b,c,d,a+d),P3=(b,d,a+d,b+c),T1=(a,b,d,c+d),
              T2=(b,d,a+d,c+d),T3=(a,b,c,c+d),T4=(b,c,a+d,c+d),T5=(a,c,a+d,c+d))
    actual=''.join(str(int(x<0)) for x in args[r['layout']])
    require(actual==r['actual'] and (not inside or actual!=r['assumed']),'Row rejection')
print('Verified the preceding 83 sources, second transcripts and all 21 candidate records.')
# This edition closes the three statements with the geometric conditions.
require(len(old65)==1500 and old64<=old65<=set(sources), '1500 reference set')
old66={s.split()[1] for s in (v/'logs/replay66.log').read_text().splitlines() if s.startswith('Passed ')}
require(len(old66)==1721 and old65<=old66<=set(sources),'1721 reference set')
added66=old66-old65
require(len(added66)==221 and all(m.startswith('Plus.Gate66') for m in added66),'New study modules')
for f in ['Case','Map','Run']:
    require(sum(m.startswith('Plus.Gate66'+f) for m in added66)==65, 'Cell family '+f)
require(sum(sources[k].read_bytes().count(b'\n') for k in added66)==52745,'New line count')
require((v/'logs/roots66.log').read_bytes()==b'','Root replay')
require((v/'logs/grid66.log').read_bytes()==(v/'logs/grid65.log').read_bytes(),'Projection audit')
rep=(v/'logs/second66.log').read_text().splitlines()
require(rep[-4:]==['Matched '+e for e in ('Roots','AuditAll','Trace66','Claims')],'Second transcripts')
require(len(rep)==226 and {a.split()[1] for a in rep[:-4]}==added66|{'Plus'},'Second build coverage')
for row in rep[:-4]:
    act,k,digest=row.split()
    require(act=='Rebuilt',row)
    if k=='Plus':
        original=(v/'src'/'Plus.lean').read_bytes().removesuffix(b'import Plus.Work69Final\n').removesuffix(b'import Plus.Step68Final\n').removesuffix(b'import Plus.More67Finish\n')
        require(sha256(original).hexdigest()==digest,'1721 Plus hash')
    else:check_hash(sources[k],digest)
endpoints=['Gate66.study0402','Gate66.study0408','Gate66.study0518']
for ident,n in zip(['04.02','04.08','05.18'],endpoints):
    require(n in [r['declaration'] for r in references if r['study_item']==ident],ident)
trace=(v/'logs/trace66.log').read_text().splitlines()
require(trace==[n+' walls, projections, sweeps, exception lists, height lemmas #[65, 65, 257, 8, 13]'
                for n in endpoints],'Proof traces of direct statements')
for fn in ['resolved','noSystem','proofOfTable','inventory','clearTable','atLeastSix','encExact',
           'noMod','fixWidth','tenConnected','twoComponents','componentBound']:
    require('Gate66.'+fn in names,fn)
require(all(r['索引范围']=='全部匹配' for r in release if r['篇号'] in ('04','05')),'Studies 04 and 05')
def gate_csv(name):
    with (v/'audit'/name).open(encoding='utf-8') as f:return list(csv.DictReader(f))
summary=gate_csv('gate_rows.csv')
records=gate_csv('gate_heights.csv')
require(len(summary)==len({(r['cell'],r['k']) for r in summary})==257,'Cell coverage')
require(len(records)==39 and len({tuple(r.values()) for r in records})==39,'Height coverage')
require(sum(int(r['rational_positions']) for r in records)==3,'Coordinate cases')
require(len({tuple(list(r.values())[:7]) for r in records})==34,'Exceptional inputs')
require(sum(int(r['batches']) for r in summary)==480,'Finite batches')
unique={r['cell']:int(r['filters']) for r in summary}
require(len(unique)==65 and sum(unique.values())==529,'Weight inequalities')
for k,n,raw,kept,extra,hits in [(10,64,8064,671,10,11),(11,64,13440,1228,0,0),
                                (13,65,32175,2864,1,2),(17,64,116480,10107,23,26)]:
    byk=[r for r in summary if int(r['k'])==k]
    require(len(byk)==n and [sum(int(r[q]) for r in byk) for q in ['raw','kept','exceptional','heights']]==
            [raw,kept,extra,hits],('Weight ledger',k))
    require(sum(int(r['k'])==k for r in records)==hits,('Height ledger',k))
for r in records:
    k=int(r['k'])
    i,j,a,b,l=[int(r[t]) for t in ['center','bottom','right','top','left']]
    require(min(i,j,a,b,l)>0 and i+j+a+b+l==k,'Weight total')
    H=Fraction(r['height'])
    require(0<H<2 and Fraction(r['width'])==Fraction(3*i,k)/H-int(r['cell'][0]=='T')*H/2,'Center equation')
gate=(v/'logs/gate66.log').read_text()
require(gate in transcript and '312270 exact evaluations' in gate and
        '34 exceptional rows, 39 height incidences, 3 rational positions, 0 interior positions.' in gate,
        'Geometric weight calculations')
print('Checked the 221 additions, both source builds and all 39 height records.')
expected_controls=['geometric','integerBound','altered','residues','listIntegrity']
ctl=(v/'logs/controls66.log').read_text()
require([x.split("'")[1] for x in ctl.splitlines()]==['Controls66.'+q for q in expected_controls] and
        'sorryAx' not in ctl,'Regression checks')

old67={r[7:] for r in (v/'logs/replay67.log').read_text().splitlines() if r.startswith('Passed ')}
require(len(old67)==2214 and old66<=old67<=set(sources),'2214 reference set')
added67=old67-old66
require(len(added67)==493 and all(m.startswith('Plus.More67') for m in added67),'New narrow-sector modules')
require(sum(sources[k].read_bytes().count(b'\n') for k in added67)==25943,'Narrow-sector line count')
require(sum(len(re.findall(r'^(?:.*\] )?theorem ',sources[k].read_text(),re.M)) for k in added67)==1321,'New theorem headers')
require((v/'logs/roots67.log').read_bytes()==b'','Root replay')
rep=(v/'logs/second67.log').read_text().splitlines()
require(rep[-5:]==['Matched '+e for e in ('Roots','AuditAll','Trace67','Controls67','Claims')],'2214 transcripts')
require(len(rep)==499 and {a.split()[1] for a in rep[:-5]}==added67|{'Plus'},'2214 second build')
for line in rep[:-5]:
    verb,k,digest=line.split()
    require(verb=='Rebuilt','Second build status')
    if k=='Plus':
        original=(v/'src'/'Plus.lean').read_bytes().removesuffix(b'import Plus.Work69Final\n').removesuffix(b'import Plus.Step68Final\n')
        require(sha256(original).hexdigest()==digest,'2214 Plus hash')
    else:check_hash(sources[k],digest)
roots=['More67.'+n for n in ('maximum','lastWeight','rationalDelay','delay15','noEarlyJunction')]
tr=(v/'logs/trace67.log').read_text().splitlines()
require([s.split()[0] for s in tr[:5]]==roots and all(n in names for n in roots),'Five new conclusions')
for j,s in enumerate(tr[:5]):
    require(s.endswith('#[75, 153, 24, 0, 0]' if j<2 else '#[75, 153, 24, 566, 144]'),'Strip proof references')
ctl=(v/'logs/controls67.log').read_text()
require([x.split("'")[1] for x in ctl.splitlines()]==['Controls67.'+q for q in
        ('rational','wrongInverse','endpoints','denominators','distinctions','powerParity')] and 'sorryAx' not in ctl,'Six regression groups')
a=(v/'logs/strips67.log').read_text()
require(a in transcript and all(q in a for q in ['512 survive mod 32 16 survive both 0',
    '12326892','12900 affine residues 305704','837 prime occurrences 61604 least endpoint slack 6',
    '144 batches 566 unpruned divisor count 7703960',
    '467059 solvable congruences 307131 in-range numerators 0','All strip checks passed.']),'Strip audit')
require('More67.maximum' in next(r for r in items if r['id']=='15.02')['declaration'],'One-count upper and lower bounds')
require(all('More67.rationalDelay' in r['declaration'] for r in items if r['id'] in ['16.02','16.03','17.02']),'First junction')
require(tr[5:]==['More67.Scale.'+n+' checked arithmetic references '+str(t)
    for n,t in [('fromJunction',10),('alternative',16),('powerReduction',19)]],'Scale proof traces')
require(all('More67.Scale.'+n in names for n in ['powerReduction','alternative','fromEvent','fromJunction']),'Scale index')
p1=(v/'logs/power67.log').read_text()
p2=(v/'logs/factors67.log').read_text()
require(p1 in transcript and 'Total 42 173 25990866 2 0 0' in p1 and '73778833 records 1 hits 0' in p2,'Power audits')
for txt in (p1,p2):
    hit=[x for x in txt.splitlines() if x.startswith('Record ')]
    require(len(hit)==1, 'Repeated exceptional row')
    k,d,w,x,y,U,a,b,c,J=map(int,hit[0].split()[1:])
    require((k,d,w,x,y)==(1575863,1575863,47,228883,33529) and
            (U,a,b,c,J)==(d*x,466*y*y,10*x*x,24*w*w,119989756886297*466*10*24//96) and
            a-b==c and a%2==b%2==0 and J%2==1,'Parity witness')
print('Verified 493 new modules, two builds, eight proof traces and the strip calculations.')

old68={r[7:] for r in (v/'logs/replay68.log').read_text().splitlines() if r.startswith('Passed ')}
require(len(old68)==2418 and old67<=old68<=set(sources),'2418 reference set')
added68=old68-old67
require(len(added68)==204 and all(k.startswith('Plus.Step68') for k in added68),'New modules')
require(sum(k.startswith('Plus.Step68Read') for k in added68)==137,'Read batches')
require(sum(sources[k].read_bytes().count(b'\n') for k in added68)==11170,'New lines')
require(sum(len(re.findall(r'^(?:.*\] )?theorem ',sources[k].read_text(),re.M)) for k in added68)==613,'Theorem headers')
require((v/'logs/roots68.log').read_bytes()==b'','Roots 2418')
rep=(v/'logs/second68.log').read_text().splitlines()
require(rep[-5:]==['Matched '+e for e in ('Roots','AuditAll','Trace68','Controls68','Claims')],'2418 transcripts')
require(len(rep)==210 and {a.split()[1] for a in rep[:-5]}==added68|{'Plus'},'2418 second build')
for line in rep[:-5]:
    verb,k,digest=line.split()
    require(verb=='Rebuilt','Second build status')
    if k=='Plus':
        original=(v/'src'/'Plus.lean').read_bytes().removesuffix(b'import Plus.Work69Final\n')
        require(sha256(original).hexdigest()==digest,'2418 Plus hash')
    else:check_hash(sources[k],digest)
require(len({r['study_item'] for r in references})==122,'Each statement has a reference')
require(len((v/'logs/controls68.log').read_text().splitlines())==5,'Controls')
trace=(v/'logs/trace68.log').read_text().splitlines()
require(len(trace)==9 and 'Projection census uses all 137 batch proofs' in trace,'Dependencies')
for k,n in [('29.01','Cut68.straightening'),('36.03','Atoms68.minimumCuts')]:
    require(scope[k]=='proved' and (k,n) in [(r['study_item'],r['declaration']) for r in references],k)
for k in '12.01 12.02 21.01 22.01 25.02 27.01 28.01 33.01 33.02 33.03 34.01 34.02 36.02 37.02 38.01 38.02'.split():
    require(scope[k]=='partial',k)
import subprocess,sys
raw=subprocess.check_output([sys.executable,'-B',v/'audit/grid68.py',root/'companion/calc'],text=True)
require(raw==(v/'logs/grid68.log').read_text(),'Raw record and nine-tile readback')
print(raw.strip())

added69=set(sources)-old68
require(len(added69)==184 and all(k.startswith('Plus.Work69') for k in added69),'New network modules')
require(sum(sources[k].read_bytes().count(b'\n') for k in added69)==8496,'New network lines')
require(sum(len(re.findall(r'^(?:.*\] )?theorem ',sources[k].read_text(),re.M)) for k in added69)==462,'New network headers')
require((v/'logs/roots69.log').read_bytes()==b'','Roots 2602')
rep=(v/'logs/second69.log').read_text().splitlines()
require(rep[-5:]==['Matched '+e for e in ('Roots','AuditAll','Trace69','Controls69','Claims')],'2602 transcripts')
require(len(rep)==190 and {a.split()[1] for a in rep[:-5]}==added69|{'Plus'},'2602 second build')
for line in rep[:-5]:
    verb,k,digest=line.split()
    require(verb=='Rebuilt','Second network build status')
    check_hash(v/'src'/'Plus.lean' if k=='Plus' else sources[k],digest)
require([q.split("'")[1] for q in (v/'logs/controls69.log').read_text().splitlines()]==['Controls69.'+k for k in
        ('placements','twoNodes','threeNodes','projective','ends')],'Network controls')
trace=(v/'logs/trace69.log').read_text().splitlines()
require(len(trace)==11 and trace[-3:]==[f'Dual69.extract reached {i} proofs under {p}' for i,p in
        [(20,'Branch69.dropY'),(42,'Branch69.dropZ'),(68,'Crown69.clear')]],'Network proof dependencies')
for k,goals in [('01.01',['Dual69.seven','Dual69.eight']),('02.01',['Dual69.nine','Crown69.noRing','Branch69.noTriple'])]:
    require(scope[k]=='partial',k)
    for n in goals+['Dual69.extract','Floor69.joined','Rim69.fourTips','Dual69.augCount']:
        require((k,n) in [(r['study_item'],r['declaration']) for r in references],n)
network=subprocess.check_output([sys.executable,'-B',v/'audit/network69.py'],text=True)
require(network==(v/'logs/network69.log').read_text() and network in transcript,'Network certificate reproduction')
print(network.strip())
ex=v/'extension'
src70=(ex/'FaceCycles.lean').read_text().splitlines()
tab70=list(csv.DictReader((ex/'references.csv').open()))
ext70=(ex/'claims.txt').read_text()
require(len(src70)==1449 and len(tab70)==86 and len(set(r['theorem'] for r in tab70))==86,'FaceCycles size')
require([int(r['line']) for r in tab70]==[i for i,s in enumerate(src70,1) if s.startswith('theorem ')],'FaceCycles coverage')
for r in tab70:
    require(r['study_items']=={'Fan70.seven':'01.01','Fan70.eight':'01.01','Fan70.nine':'02.01'}.get(r['theorem'],'01.01 / 02.01'),'Supplemental parent statements')
    require(src70[int(r['line'])-1].split()[1]==r['theorem'].split('.',1)[1],r['theorem'])
require([r['theorem'] for r in tab70]==re.findall(r"^'(.+?)' (?:depends on axioms|does not depend on any axioms)",ext70,re.M),'FaceCycles transcript')
require(ext70.splitlines()[:5]==['FaceCycles 312 221','Supplementary modules 1',
    'Declarations 312, theorem entries 221, other entries 91',
    'Theorem dependencies #[propext, Quot.sound, Classical.choice]',
    'Other dependencies #[propext, Quot.sound, Classical.choice]'],'Supplemental declaration audit')
require('sorryAx' not in ext70 and 'error:' not in ext70,'Supplemental axiom and error check')
want70=['Dual69.extract','Face70.orbit','Face70.bothFaces','Face70.unique']+['Fan70.'+x for x in
    'exactCover noRepeat euler triangleConnected opening spine portBound noPinch walkAll links'.split()]
require(ext70.splitlines()[5:22]==['Fan70.extract reaches '+x for x in want70]+
    ['Fan70.'+x+' reaches Fan70.extract' for x in ['seven','eight','nine']],'Supplemental dependency checks')
require((ex/'replay.log').read_text()=='replaying FaceCycles\n','Supplemental kernel replay')
require((ex/'verification.log').read_text()=='FaceCycles build, replay, dependency trace and 86 theorem checks passed.\n','Supplemental check result')
require((v/'verify.sh').read_text().strip().endswith('bash extension/check.sh\nbash disks/check.sh --all'),'Supplemental verification command')
print('FaceCycles transcript matched all 86 named results and 17 dependencies.')
d=v/'disks'
modules77='Words BoundaryRecursion PolygonEnumeration Turning Directions Patterns SearchCompleteness IntegerModel RecordTransfer Reconstruction EndChecks'.split()
tab77=list(csv.DictReader((d/'references.csv').open()))
text77=(d/'claims.txt').read_text()
body77=(d/'proof.log').read_text()
commands77=(d/'Audit.lean').read_text()
raw77=[(m,(d/(m+'.lean')).read_text().splitlines()) for m in modules77]
require(len(modules)+1+len(modules77)==2614 and sum(len(lines) for _,lines in raw77)==5408,'Proof counts')
require(len(src70)+311303+5408==318160,'Combined source lines')
found77=[]
for m,ls in raw77:
    for i,line in enumerate(ls,1):
        if line.startswith('namespace '): ns=line.split()[1]
        if line.startswith('theorem '): found77.append((m,ns+'.'+line.split()[1],i))
        require(not re.match(r'^\s*(?:axiom|unsafe|sorry|admit|opaque|native_decide)\b',line),'Unverified source in '+m)
require([(r['module'],r['theorem'],int(r['line'])) for r in tab77]==found77,'Proof locations')
names77=[t for m,t,i in found77]
require(len(tab77)==len(set(names77))==371,'Named theorem counts')
require(not set(names77).intersection(set(names)|{r['theorem'] for r in tab70}),'Duplicate declaration')
require(all(r['study_items'] in {'01.01','02.01','01.01 / 02.01'} for r in tab77),'Study references')
require(names77==re.findall(r"^'(.+?)' (?:depends on axioms|does not depend on any axioms)",text77,re.M),'All 371 axiom checks')
require(names77==re.findall(r'^#check (.+)$',commands77,re.M)==re.findall(r'^#print axioms (.+)$',commands77,re.M),'All proof audit commands')
require(modules77==re.findall(r'^replaying (\S+)$',body77,re.M),'All kernel replays')
require(not any(w in text77+body77 for w in ('sorryAx','leanTrustCompiler','native_decide','error:','warning:')),'Proof transcripts')
require({a for g in re.findall(r'depends on axioms: \[(.*?)\]',text77) for a in g.split(', ')}==axioms,'Axioms in new proofs')
overview77=text77.splitlines()[:15]
require([row.split()[0] for row in overview77[:11]]==modules77,'Audited modules')
require([sum(int(row.split()[j]) for row in overview77[:11]) for j in (1,2)]==[1651,1277],'Declaration totals')
require(overview77[11:13]==['Supplementary modules 11','Declarations 1651, theorem entries 1277, other entries 374'],'Declaration summary')
require(all(set(row.split('#[')[1][:-1].split(', '))==axioms for row in overview77[-2:]),'Module-wide axiom sets')
pairs77=[(s,t) for s,group in re.findall(r'^#eval followsBody +\x60(\S+) +\[(.+)\]$',commands77,re.M) for t in re.findall(r'\x60([\w.]+)',group)]
require(len(set(pairs77))==len(pairs77)==64 and pairs77==re.findall(r'^(\S+) reaches (\S+)$',text77,re.M),'64 proof dependency paths')
require({('Rebuild77.nine','Rebuild77.actual'),('Rebuild77.smallOrders','Rebuild77.actual'),('Readback.twelve','Readback.verified42'),('Polygon72.disks','Disk71.peel')}.issubset(set(pairs77)),'Principal dependencies')
require(sum(line.strip()=='decide +kernel' for line in raw77[-1][1])==7,'Terminal batches')
require([(line.split()[0],line.split()[1]) for line in (d/'builds.log').read_text().splitlines()[1:]]==[('Matched',m) for m in modules77],'Build record')
for line in (d/'builds.log').read_text().splitlines()[1:]:
    _,m,h1,h2,h3,h4=line.split()
    check_hash(d/(m+'.lean'),h1)
    require(h2==h3 and len(h2)==64 and h4==sha256(('replaying '+m+'\n').encode()).hexdigest(),'Build agreement for '+m)
for k,obj in [('01.01','Rebuild77.Remaining'),('02.01','Rebuild77.FinalCheck')]:
    a=next(s for s in items if s['id']==k)
    require(scope[k]=='partial' and obj in a['audit_scope'] and 'Rebuild77.actual' in a['audit_scope'],k)
print('New proof checks passed for 11 modules, 371 named results and 64 dependency paths.')
def tally77(file,wanted):
    data=(d/file).read_text().splitlines()[1:-1]
    rows=[v.split() for v in data if not v.startswith('total ')]
    require([(int(r[0]),int(r[1])) for r in rows]==[(k,r) for k in (7,8,9) for r in range(4,k+1)],file+' groups')
    require(all(re.fullmatch('[0-9a-f]{64}',row[-1]) for row in rows),file+' digests')
    for k in (7,8,9):
        totals=[sum(int(row[i]) for row in rows if int(row[0])==k) for i in range(2,len(rows[0])-1)]
        require(totals==wanted[k] and 'total '+str(k)+' '+' '.join(map(str,totals)) in data,file+str(k))
    return rows
disks77=tally77('disks.log',{7:[331,95,1635,331,41],8:[2131,451,15129,2229,221],9:[14435,2270,168934,17790,1405]})
angles77=tally77('angles.log',{7:[41,23196,10696],8:[221,504047,303193],9:[1405,11543964,8771834]})
require(all(a[-2]==b[2] for a,b in zip(disks77,angles77)),'Disk counts per rim')
require([sum(int(r[i]) for r in angles77) for i in (2,3,4)]==[1667,12071207,9085723],'Table and orbit counts')
require((d/'loose.log').read_text().splitlines()==['7 41 11673','8 221 353842'],'Six-unit control')
require(re.findall(r'\d+',(d/'records.log').read_text())==['42','378','374','12','30','16','504','42'],'Terminal controls')
require((d/'verification.log').read_text().splitlines()==[
 'Disk, direction, coordinate and record proofs passed with their dependency checks.',
 'All 15 disk sets agree.',
 'The earlier order 7 and 8 totals agree with the six-unit setting.',
 'All 1,667 comparisons passed, covering 12,071,207 unquotiented gap and direction tables.'],'Verification results')
print('Checked the program records for 15 disk sets, 1,667 representatives, 12,071,207 tables and 42 terminal records.')

# Exact certificates and checked examples for the junction and arithmetic layer.
import gzip
a90=v/'linear'
mods90=(a90/'modules.txt').read_text().splitlines()
ref90=list(csv.DictReader((a90/'references.csv').open()))
text90=(a90/'claims.txt').read_text()
proof90=(a90/'proof.log').read_text()
audit90=(a90/'AuditArithmetic.lean').read_text()
src90={f.stem for f in a90.glob('*.lean')}-{'AuditArithmetic','LabelsDriver','Wire','Stream','Inspect'}
require(len(mods90)==len(src90)==229 and set(mods90)==src90,'Proof module list')
require(len(modules)+1+len(modules77)+len(mods90)==2843,'Total modules')
seen90=set()
found90=[]
lines90=0
for mod in mods90:
    source=(a90/(mod+'.lean')).read_text()
    require((set(re.findall(r'^import (\w+)',source,re.M))&src90)<=seen90,'Build order '+mod)
    seen90.add(mod)
    require(not re.search(r'\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|opaque|leanTrustCompiler)\b',source),'Unchecked source in '+mod)
    ns=''
    for i,line in enumerate(source.splitlines(),1):
        lines90+=1
        if line.startswith('namespace '):ns=line.split()[1]
        m=re.match(r'^(?:@\[simp\] )?theorem (\S+)',line)
        if m:found90.append((mod,ns+'.'+m.group(1),i))
require(lines90==29266 and 318160+lines90==347426,'Lean source line counts')
require([(r['module'],r['theorem'],int(r['line'])) for r in ref90]==found90,'Names and locations')
require(all(r['study_items'] in {'01.01','02.01','01.01 / 02.01'} for r in ref90),'Science index')
names90=[t for m,t,i in found90]
require(len(set(names90))==len(found90)==512 and set(names90).isdisjoint(set(names77)|set(names)|{r['theorem'] for r in tab70}),'Unique names')
require(names90==re.findall(r'^#check (.+)$',audit90,re.M)==re.findall(r'^#print axioms (.+)$',audit90,re.M),'Type and axiom requests')
require(names90==re.findall(r"^'(.+?)' (?:depends on axioms|does not depend on any axioms)",text90,re.M),'Individual axiom reports')
require(mods90==re.findall(r'^replaying (\S+)$',proof90,re.M),'Kernel replays')
require(not any(x in text90+proof90 for x in ('sorryAx','leanTrustCompiler','native_decide','error:','warning:')),'Clean proof transcripts')
require({a for g in re.findall(r'depends on axioms: \[(.*?)\]',text90) for a in g.split(', ')}==axioms,'Proof axiom sets')
overview90=text90.splitlines()
m90=len(mods90)
require(sorted(row.split()[0] for row in overview90[:m90])==sorted(mods90),'Environment inventory')
n90,t90=[sum(int(row.split()[i]) for row in overview90[:m90]) for i in (1,2)]
require(overview90[m90:m90+2]==[f'Supplementary modules {m90}',f'Declarations {n90}, theorem entries {t90}, other entries {n90-t90}'],'Inventory counts')
require(all(set(row.split('#[')[1][:-1].split(', '))==axioms for row in overview90[m90+2:m90+4]),'Module-wide axiom sets')
pairs90=[(s,t) for s,group in re.findall(r'^#eval followsBody +\x60(\S+) +\[(.+)\]$',audit90,re.M) for t in re.findall(r'\x60([\w.]+)',group)]
require(len(set(pairs90))==len(pairs90)==388 and pairs90==re.findall(r'^(\S+) reaches (\S+)$',text90,re.M),'Dependency reports')
require({('NodeFloor90.minimum',p+'.fiveNodes') for p in ('Quads83','Leaf89','Tree88')}|{('Leaf89.reduce','Twin89.excluded'),('Orbit87.nine','Orbit87.passed'),('Screening85.nine','Window80.valid')}<=set(pairs90),'Critical paths')
build90=(a90/'builds.log').read_text().splitlines()[1:]
require([l.split()[0] for l in build90]==mods90,'Source records')
pos90=0
for line in build90:
    mod,h1,h2,h3,h4=line.split()
    check_hash(a90/(mod+'.lean'),h1)
    marker='replaying '+mod+'\n'
    next90=proof90.index(marker,pos90)
    require(len(h2)==64 and h3==sha256(proof90[pos90:next90].encode()).hexdigest() and h4==sha256(marker.encode()).hexdigest(),'Proof log '+mod)
    pos90=next90+len(marker)
require(pos90==len(proof90),'Trailing kernel transcript')
require(sum(1 for m in mods90 if m.startswith(('LeafCover','TreeCover')) and m[-1].isdigit())==29,'Groups of triangulations')
require(sum(t.startswith(('Intervals86.passed','Intervals87.passed')) for t in names90)==38,'Interval certificates')
print('Verified',m90,'additional proof modules,',lines90,'lines,',len(names90),'named results,',len(pairs90),'dependency paths.')
def file90(n):return (a90/n).read_text().splitlines()
def rows90(n):return [s.split() for s in file90(n)]
require([q[:4] for q in rows90('maps.log')[1:] if q[0]!='extra']==rows90('labels.log'),'Rotation maps')
profiles90=rows90('profile.log')[1:]
overview90=[list(map(int,[q[0],*q[2:]])) for q in profiles90 if q[1]=='total']
require(overview90==[[7,1635,649,336,313,25,25656,20927,0,0,4729],[8,15129,10903,2880,8023,286,682624,641488,0,0,41136],[9,168934,137021,0,137021,2384,18279295,17887411,391737,37,110]],'Active counts')
total90=0
for k90 in (7,8,9):
    sub=[q for q in profiles90 if int(q[0])==k90]
    require([sum(int(t) for t in col) for col in zip(*(q[2:] for q in sub[:-1]))]==list(map(int,sub[-1][2:])),'Per-rim totals')
    require(all(int(q[3])==int(q[4])+int(q[5]) and int(q[7])==sum(map(int,q[8:])) for q in sub),'Counts after filtering')
    word90=file90(f'all{k90}.txt')
    old=file90(f'ordered{k90}.txt')
    require(word90[:len(old)]==old,'Prefix of ordered disks')
    before=rows90(f'counts{k90}.txt')
    after=rows90(f'second{k90}.txt')
    require(len(before)==len(old) and len(word90)==len(before)+len(after),'Representative counts')
    tables=before+[q[:2]+q[3:] for q in after]
    require(all(q[0]==str(k90) and int(q[1])==j and q[2]==word90[j].split()[1] and int(q[3])==sum(map(int,q[4:8])) for j,q in enumerate(tables)),'Per-disk checks')
    require(all(int(q[4])==int(before[int(q[2])][3]) for q in after),'Mirror table counts')
    total90+=sum(int(q[3]) for q in tables)
    suffix='.txt' if k90==9 else '.txt.gz'
    hist=Counter()
    for label90 in ('left','more'):
        raw90=(a90/f'{label90}{k90}{suffix}').read_bytes()
        if suffix.endswith('.gz'):raw90=gzip.decompress(raw90)
        keys90={}
        for row in raw90.decode().splitlines():
            i,j,x=row.split()
            a,b=int(i),int(j)
            require(0<=a<len(word90) and 0<=b<int(tables[a][3]) and (a,b) not in keys90 and len(x)==2*sum(map(len,word90[a].split()[2:])),'Residual reference')
            keys90[a,b]=1
            hist[a]+=1
        if k90==9:
            tag='transports.txt' if label90=='left' else 'mirrors.txt'
            transports=rows90(tag)
            require([(int(q[0]),int(q[1])) for q in transports]==list(keys90),'Matched residual order')
            require(all(0<=int(q[2])<42 and 0<=int(q[3])<12 and sorted(map(int,q[4:]))==list(range(9)) for q in transports),'Coordinate frame and permutation')
            terms=sorted(a90.glob('Terminals*.lean')) if label90=='left' else [a90/'ExtraLedger.lean']
            written=[row for f in terms for row in f.read_text().splitlines() if re.match(r'^ ⟨\d+,\d+,\d+,\[',row)]
            require(len(written)==len(transports),'Terminal rows')
            for row,vals in zip(written,transports):
                i,j,c,sym,*p=map(int,vals)
                require(row.startswith(f' ⟨{i},{j},{c},{p},{sym},['),'Terminal metadata')
        if label90=='more':
            r90=next(q for q in rows90('second.log')[1:] if int(q[0])==k90)
            require(int(r90[1])==len(after) and list(map(int,r90[2:8]))==[sum(int(q[i]) for q in after) for i in range(4,10)],'Second totals')
            check_hash(a90/f'second{k90}.txt',r90[-2])
            require(sha256(raw90).hexdigest()==r90[-1],'Mirror residual digest')
        else:
            require(['retained',str(k90),sha256(raw90).hexdigest()] in rows90('census.log'),'Initial residual digest')
    require(all(hist[j]==int(t[7]) for j,t in enumerate(tables)),'Per-disk residual counts')
require(total90==18989181,'Total native input')
require({int(q[2]) for q in rows90('transports.txt')}==set(range(42)),'Every historical index used')
print('Checked 2,911 disk records, 18,989,181 arithmetic decisions and 110 terminal links. See the next layer for the geometric cover.')
for suffix90,filename90,case90,t90 in [('base','left9.txt','IntervalExamples.lean',24),('mirror','more9.txt','ExtraIntervals.lean',14)]:
    pos90=rows90('positions-'+suffix90+'.log')[1:]
    rem90=[(q[0],q[1],q[3]) for q in pos90 if q[2]=='record']
    require(sorted(rem90)==sorted(tuple(q) for q in rows90(filename90)),'Indexed terminal controls')
    it90=[(q[0],q[1]) for q in pos90 if q[2]=='interval']
    require(len(pos90)==len(rem90)+t90 and len(it90)==t90,'Interval controls')
    require(sorted(it90)==sorted(re.findall(r'^def test\d+ : Trial := ⟨(\d+),(\d+),',file90(case90)[0]+'\n'+'\n'.join(file90(case90)[1:]),re.M)),'Positional checks for intervals')
print('Checked the disk and direction indices of 148 explicit order-nine inputs.')

a96=v/'cover'
mods96=(a96/'modules.txt').read_text().splitlines()
ref96=list(csv.DictReader((a96/'references.csv').open()))
text96=(a96/'claims.txt').read_text()
proof96=(a96/'proof.log').read_text()
audit96=(a96/'AuditCover.lean').read_text()
src96={f.stem for f in a96.glob('*.lean')}-{'AuditCover','RunKeys'}
require(len(mods96)==len(src96)==188 and set(mods96)==src96,'Proof module list')
require(len(modules)+1+len(modules77)+len(mods90)+len(mods96)==3031,'Total modules')
seen96=set()
found96=[]
lines96=0
for mod in mods96:
    source=(a96/(mod+'.lean')).read_text()
    require((set(re.findall(r'^import (\w+)',source,re.M))&src96)<=seen96,'Build order '+mod)
    seen96.add(mod)
    require(not re.search(r'\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|opaque|leanTrustCompiler)\b',source),'Unchecked source in '+mod)
    ns=''
    for i,line in enumerate(source.splitlines(),1):
        lines96+=1
        if line.startswith('namespace '):ns=line.split()[1]
        m=re.match(r'^(?:@\[simp\] )?theorem (\S+)',line)
        if m:found96.append((mod,ns+'.'+m.group(1),i))
require(lines96==8035 and 347426+lines96==355461,'Lean source line counts')
require([(r['module'],r['theorem'],int(r['line'])) for r in ref96]==found96,'Names and locations')
require(all(r['study_items'] in {'01.01','02.01','01.04','01.01 / 02.01'} for r in ref96),'Science index')
names96=[t for m,t,i in found96]
require(len(set(names96))==len(found96)==1391 and set(names96).isdisjoint(set(names90)|set(names77)|set(names)|{r['theorem'] for r in tab70}),'Unique names')
require(names96==re.findall(r'^#check (.+)$',audit96,re.M)==re.findall(r'^#print axioms (.+)$',audit96,re.M),'Type and axiom requests')
require(names96==re.findall(r"^'(.+?)' (?:depends on axioms|does not depend on any axioms)",text96,re.M),'Individual axiom reports')
require(mods96==re.findall(r'^replaying (\S+)$',proof96,re.M),'Kernel replays')
require(not any(x in text96+proof96 for x in ('sorryAx','leanTrustCompiler','native_decide','error:','warning:')),'Clean proof transcripts')
require({a for g in re.findall(r'depends on axioms: \[(.*?)\]',text96) for a in g.split(', ')}==axioms,'Proof axiom sets')
overview96=text96.splitlines()
m96=len(mods96)
require(sorted(row.split()[0] for row in overview96[:m96])==sorted(mods96),'Environment inventory')
n96,t96=[sum(int(row.split()[i]) for row in overview96[:m96]) for i in (1,2)]
require(overview96[m96:m96+2]==[f'Supplementary modules {m96}',f'Declarations {n96}, theorem entries {t96}, other entries {n96-t96}'],'Inventory counts')
require(all(set(row.split('#[')[1][:-1].split(', '))==axioms for row in overview96[m96+2:m96+4]),'Module-wide axiom sets')
pairs96=[(s,t) for s,group in re.findall(r'^#eval followsBody +\x60(\S+) +\[(.+)\]$',audit96,re.M) for t in re.findall(r'\x60([\w.]+)',group)]
require(len(set(pairs96))==len(pairs96)==328 and pairs96==re.findall(r'^(\S+) reaches (\S+)$',text96,re.M),'Dependency reports')
build96=(a96/'builds.log').read_text().splitlines()[1:]
require([l.split()[0] for l in build96]==mods96,'Source records')
pos96=0
for line in build96:
    mod,h1,h2,h3,h4=line.split()
    check_hash(a96/(mod+'.lean'),h1)
    marker='replaying '+mod+'\n'
    next96=proof96.index(marker,pos96)
    require(len(h2)==64 and h3==sha256(proof96[pos96:next96].encode()).hexdigest() and h4==sha256(marker.encode()).hexdigest(),'Proof log '+mod)
    pos96=next96+len(marker)
require(pos96==len(proof96),'Trailing kernel transcript')

require({('Checks96.classification','Mirror95.reduceNine'),('Mirror95.mark','Mirror95.nodeIff'),('Checks96.minimum','Mirror95.reduceEight'),('Motion94.realize','Motion94.noMotion'),('Atlas91.coversEight','Atlas91.G84.enumerated'),('Motion94.compare','Balance93.rigid')}<=set(pairs96),'Required dependency edges')
require('bash ../cover/proofs.sh' in (a90/'proofs.sh').read_text(),'Reproduction route')
require(n96==3549 and t96==2233,'Cover environment')
require('Checks96.minimum' in items[0]['audit_scope'] and 'Checks96.classification' in items[4]['audit_scope'],'Updated tasks')
require('Balance93.rigid' in items[3]['audit_scope'],'Rigidity reference')
print('Checked',m96,'additional modules,',lines96,'lines,',len(names96),'named results and',len(pairs96),'dependency paths.')
import subprocess,sys
output96=subprocess.check_output([sys.executable,'-B',str(a96/'check.py')])
require(output96==(a96/'counts.log').read_bytes(),'Recomputed canonical keys, mirror partners, positions and symmetry data')
require([s for s in (a96/'derived.log').read_text().splitlines() if 'Counter(' not in s]==output96.decode().splitlines(),'Symmetry audit')
preferred96=[[int(t) for t in line.split()[2:]] for line in output96.decode().splitlines() if 'total' in line]
require(preferred96==[[25,18,21866,17363,0,0,4503,115,4388],[286,180,503953,467687,0,0,36266,247,36019],[2384,1333,11543952,11244973,298864,23,92,20,72]],'Mirror-reduced table counts')
require(len((a96/'positions.log').read_text().splitlines())==404,'Direction positions')
print('The 3031 proof modules contain 355461 source lines. The new geometric reduction retains 18, 180 and 1333 representatives in the census.')

a103=v/'algebra'
mods103=(a103/'modules.txt').read_text().splitlines()
ref103=list(csv.DictReader((a103/'references.csv').open()))
text103=(a103/'claims.txt').read_text()
proof103=(a103/'proof.log').read_text()
audit103=(a103/'AuditArea.lean').read_text()
src103={f.stem for f in a103.glob('*.lean')}-{'AuditArea','RunSystems','RunCharts','RunDisk'}
require(len(mods103)==len(src103)==79 and set(mods103)==src103,'Proof module list')
require(len(modules)+1+len(modules77)+len(mods90)+len(mods96)+len(mods103)==3110,'Total modules')
seen103=set()
found103=[]
lines103=0
for mod in mods103:
    source=(a103/(mod+'.lean')).read_text()
    require((set(re.findall(r'^import (\w+)',source,re.M))&src103)<=seen103,'Build order '+mod)
    seen103.add(mod)
    require(not re.search(r'\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|opaque|leanTrustCompiler)\b',source),'Unchecked source in '+mod)
    ns=''
    for i,line in enumerate(source.splitlines(),1):
        lines103+=1
        if line.startswith('namespace '):ns=line.split()[1]
        m=re.match(r'^(?:@\[simp\] )?theorem (\S+)',line)
        if m:found103.append((mod,ns+'.'+m.group(1),i))
require(lines103==5455 and 355461+lines103==360916,'Lean source line counts')
require([(r['module'],r['theorem'],int(r['line'])) for r in ref103]==found103,'Names and locations')
require(all(r['study_items'] in {'01.01'} for r in ref103),'Science index')
names103=[t for m,t,i in found103]
require(len(set(names103))==len(found103)==221 and set(names103).isdisjoint(set(names96)|set(names90)|set(names77)|set(names)|{r['theorem'] for r in tab70}),'Unique names')
require(names103==re.findall(r'^#check (.+)$',audit103,re.M)==re.findall(r'^#print axioms (.+)$',audit103,re.M),'Type and axiom requests')
require(names103==re.findall(r"^'(.+?)' (?:depends on axioms|does not depend on any axioms)",text103,re.M),'Individual axiom reports')
require(mods103==re.findall(r'^replaying (\S+)$',proof103,re.M),'Kernel replays')
require(not any(x in text103+proof103 for x in ('sorryAx','leanTrustCompiler','native_decide','error:','warning:')),'Clean proof transcripts')
require({a for g in re.findall(r'depends on axioms: \[(.*?)\]',text103) for a in g.split(', ')}==axioms,'Proof axiom sets')
overview103=text103.splitlines()
m103=len(mods103)
require(sorted(row.split()[0] for row in overview103[:m103])==sorted(mods103),'Environment inventory')
n103,t103=[sum(int(row.split()[i]) for row in overview103[:m103]) for i in (1,2)]
require(overview103[m103:m103+2]==[f'Supplementary modules {m103}',f'Declarations {n103}, theorem entries {t103}, other entries {n103-t103}'],'Inventory counts')
require(all(set(row.split('#[')[1][:-1].split(', '))==axioms for row in overview103[m103+2:m103+4]),'Module-wide axiom sets')
pairs103=[(s,t) for s,group in re.findall(r'^#eval followsBody +\x60(\S+) +\[(.+)\]$',audit103,re.M) for t in re.findall(r'\x60([\w.]+)',group)]
require(len(set(pairs103))==len(pairs103)==144 and pairs103==re.findall(r'^(\S+) reaches (\S+)$',text103,re.M),'Dependency reports')
build103=(a103/'builds.log').read_text().splitlines()[1:]
require([l.split()[0] for l in build103]==mods103,'Source records')
pos103=0
for line in build103:
    mod,h1,h2,h3,h4=line.split()
    check_hash(a103/(mod+'.lean'),h1)
    marker='replaying '+mod+'\n'
    next103=proof103.index(marker,pos103)
    require(len(h2)==64 and h3==sha256(proof103[pos103:next103].encode()).hexdigest() and h4==sha256(marker.encode()).hexdigest(),'Proof log '+mod)
    pos103=next103+len(marker)
require(pos103==len(proof103),'Trailing kernel transcript')


require({('Unary103.minimum','Unary103.result'),('Unary103.minimum','Unary103.invariant'),('Unary103.minimum','Unary103.Elim08.verified'),('Check102.fromBoolean','Check102.catalogSafe'),('Check102.fromBoolean','Batch101.Strict25.verified'),('Check102.reduced','Local102.ChartProof05.verified'),('Sparse97.exclude','Prime98.projective')}<=set(pairs103),'Arithmetic dependencies')
require('bash ../algebra/proofs.sh' in (a96/'proofs.sh').read_text(),'Reproduction route')
require(n103==1383 and t103==649,'Arithmetic environment')
require('Unary103.minimum' in items[0]['audit_scope'],'Updated minimum theorem')
print('Checked',m103,'additional modules,',lines103,'lines,',len(names103),'named results and',len(pairs103),'dependency paths.')
output103=subprocess.check_output([sys.executable,'-B',str(a103/'check.py')])
require(output103==(a103/'counts.log').read_bytes(),'Recomputed arithmetic inventory and literals')
require((a103/'executed.log').read_text().splitlines()[-1]=='PASS 16597 systems, six negative controls, 40385 charts, 198 disks, 525819 tables.','Recorded compiled run')
print('Verified the previous arithmetic layer including all 1005 unary entries.')

a104=v/'blocks'
mods104=(a104/'modules.txt').read_text().splitlines()
ref104=list(csv.DictReader((a104/'references.csv').open()))
text104=(a104/'claims.txt').read_text()
proof104=(a104/'proof.log').read_text()
audit104=(a104/'AuditBlocks.lean').read_text()
src104={f.stem for f in a104.glob('*.lean')}-{'AuditBlocks','RunArchive','RunSeven'}
require(len(mods104)==len(src104)==870 and set(mods104)==src104,'Proof module list')
require(len(modules)+1+len(modules77)+len(mods90)+len(mods96)+len(mods103)+len(mods104)==3980,'Total modules')
seen104=set()
found104=[]
lines104=0
for mod in mods104:
    source=(a104/(mod+'.lean')).read_text()
    require((set(re.findall(r'^import (\w+)',source,re.M))&src104)<=seen104,'Build order '+mod)
    seen104.add(mod)
    require(not re.search(r'\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|opaque|leanTrustCompiler)\b',source),'Unchecked source in '+mod)
    ns=''
    for i,line in enumerate(source.splitlines(),1):
        lines104+=1
        if line.startswith('namespace '):ns=line.split()[1]
        m=re.match(r'^(?:@\[simp\] )?theorem (\S+)',line)
        if m:found104.append((mod,ns+'.'+m.group(1),i))
require(lines104==52427 and 360916+lines104==413343,'Lean source line counts')
require([(r['module'],r['theorem'],int(r['line'])) for r in ref104]==found104,'Names and locations')
require(all(r['study_items'] in {'01.01'} for r in ref104),'Science index')
names104=[t for m,t,i in found104]
require(len(set(names104))==len(found104)==2802 and set(names104).isdisjoint(set(names103)|set(names96)|set(names90)|set(names77)|set(names)|{r['theorem'] for r in tab70}),'Unique names')
require(names104==re.findall(r'^#check (.+)$',audit104,re.M)==re.findall(r'^#print axioms (.+)$',audit104,re.M),'Type and axiom requests')
require(names104==re.findall(r"^'(.+?)' (?:depends on axioms|does not depend on any axioms)",text104,re.M),'Individual axiom reports')
require(mods104==re.findall(r'^replaying (\S+)$',proof104,re.M),'Kernel replays')
require(not any(x in text104+proof104 for x in ('sorryAx','leanTrustCompiler','native_decide','error:','warning:')),'Clean proof transcripts')
require({a for g in re.findall(r'depends on axioms: \[(.*?)\]',text104) for a in g.split(', ')}==axioms,'Proof axiom sets')
overview104=text104.splitlines()
m104=len(mods104)
require(sorted(row.split()[0] for row in overview104[:m104])==sorted(mods104),'Environment inventory')
n104,t104=[sum(int(row.split()[i]) for row in overview104[:m104]) for i in (1,2)]
require(overview104[m104:m104+2]==[f'Supplementary modules {m104}',f'Declarations {n104}, theorem entries {t104}, other entries {n104-t104}'],'Inventory counts')
require(all(set(row.split('#[')[1][:-1].split(', '))==axioms for row in overview104[m104+2:m104+4]),'Module-wide axiom sets')
pairs104=[(s,t) for s,group in re.findall(r'^#eval followsBody +\x60(\S+) +\[(.+)\]$',audit104,re.M) for t in re.findall(r'\x60([\w.]+)',group)]
require(len(set(pairs104))==len(pairs104)==985 and pairs104==re.findall(r'^(\S+) reaches (\S+)$',text104,re.M),'Dependency reports')
build104=(a104/'builds.log').read_text().splitlines()[1:]
require([l.split()[0] for l in build104]==mods104,'Source records')
pos104=0
for line in build104:
    mod,h1,h2,h3,h4=line.split()
    check_hash(a104/(mod+'.lean'),h1)
    marker='replaying '+mod+'\n'
    next104=proof104.index(marker,pos104)
    require(len(h2)==64 and h3==sha256(proof104[pos104:next104].encode()).hexdigest() and h4==sha256(marker.encode()).hexdigest(),'Proof log '+mod)
    pos104=next104+len(marker)
require(pos104==len(proof104),'Trailing kernel transcript')



require({('Pack104.minimum','Pack104.FullRecords.verified'),('Pack104.minimum','Pack104.pullBan'),('Pack104.minimum','Pack104.readZero'),('Pack104.exactBank','Pack104.remainingIff'),('Pack104.exactRequests','Pack104.classified'),('Pack104.Worked.directAll','Pack104.Worked.quartic'),('Pack104.pointwise','Pack104.SignedInput29.verified'),('Pack104.seven','Checks96.seven')}<=set(pairs104),'Subsystem dependencies')
require('bash ../blocks/proofs.sh' in (a103/'proofs.sh').read_text() and '../blocks/replay.py' in (a103/'run.sh').read_text(),'Reproduction route')
require('Pack104.minimum' in items[0]['audit_scope'] and 'Close105.minimum' in items[0]['audit_scope'],'Updated minimum theorem')
require(not set(mods104).intersection(set(mods103)|set(mods96)|set(mods90)|set(modules77)),'Fresh module names')
require(n104==8803 and t104==4991,'Subsystem environment')
print('Checked',m104,'additional modules,',lines104,'lines,',len(names104),'named results and',len(pairs104),'dependency paths.')
for script,log in [('check.py','counts.log'),('rebuild.py','rebuilt.log')]:
    data=subprocess.check_output([sys.executable,'-B',str(a104/script)])
    require(data==(a104/log).read_bytes(),'Recomputed '+log)
def proof_counts104():
    transcript=(a104/'proposals.log').read_text().splitlines()
    entries=[l.split() for l in transcript[:-1]]
    import ast
    keys=ast.literal_eval((a104/'Residue7.lean').read_text().split('def list0 : List Nat := ')[1].splitlines()[0])
    require([int(row[1]) for row in entries]==keys and len(keys)==160 and all(row[0]=='PASS' for row in entries),'Seven-tile proposal manifest')
    require(sum(int(r[3]) for r in entries)==4885 and sum(int(r[5]) for r in entries)==6155,'Seven-tile proposal size')
proof_counts104()
require((a104/'records.log').read_text().splitlines()[0]=='PASS 4 positive controls, 12 negative controls.','Control outcomes')
require((a104/'records.log').read_text().splitlines()[-1]=='PASS 16597 archive rows, 8533 matching records, 7847 remaining keys.','Read-back result')
require((a104/'replayed.log').read_text().splitlines()[-1]=='PASS 198 complete disk blocks with the reduced arithmetic databases.','Repeated disk check')
print('Verified the previous subsystem layer and its 160 seven-tile proposals.')

a105=v/'seven'
mods105=(a105/'modules.txt').read_text().splitlines()
ref105=list(csv.DictReader((a105/'references.csv').open()))
text105=(a105/'claims.txt').read_text()
proof105=(a105/'proof.log').read_text()
audit105=(a105/'AuditSeven.lean').read_text()
src105={f.stem for f in a105.glob('*.lean')}-{'AuditSeven','RunLookups','RunControls'}
require(len(mods105)==len(src105)==512 and set(mods105)==src105,'Proof module list')
require(len(modules)+1+len(modules77)+len(mods90)+len(mods96)+len(mods103)+len(mods104)+len(mods105)==4492,'Total modules')
seen105=set()
found105=[]
lines105=0
for mod in mods105:
    source=(a105/(mod+'.lean')).read_text()
    require((set(re.findall(r'^import (\w+)',source,re.M))&src105)<=seen105,'Build order '+mod)
    seen105.add(mod)
    require(not re.search(r'\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|opaque|leanTrustCompiler)\b',source),'Unchecked source in '+mod)
    ns=''
    for i,line in enumerate(source.splitlines(),1):
        lines105+=1
        if line.startswith('namespace '):ns=line.split()[1]
        m=re.match(r'^(?:@\[simp\] )?theorem (\S+)',line)
        if m:found105.append((mod,ns+'.'+m.group(1),i))
require(lines105==57758 and 413343+lines105==471101,'Lean source line counts')
require([(r['module'],r['theorem'],int(r['line'])) for r in ref105]==found105,'Names and locations')
require(all(r['study_items'] in {'01.01'} for r in ref105),'Science index')
names105=[t for m,t,i in found105]
require(len(set(names105))==len(found105)==2236 and set(names105).isdisjoint(set(names104)|set(names103)|set(names96)|set(names90)|set(names77)|set(names)|{r['theorem'] for r in tab70}),'Unique names')
require(names105==re.findall(r'^#check (.+)$',audit105,re.M)==re.findall(r'^#print axioms (.+)$',audit105,re.M),'Type and axiom requests')
require(names105==re.findall(r"^'(.+?)' (?:depends on axioms|does not depend on any axioms)",text105,re.M),'Individual axiom reports')
require(mods105==re.findall(r'^replaying (\S+)$',proof105,re.M),'Kernel replays')
require(not any(x in text105+proof105 for x in ('sorryAx','leanTrustCompiler','native_decide','error:','warning:')),'Clean proof transcripts')
require({a for g in re.findall(r'depends on axioms: \[(.*?)\]',text105) for a in g.split(', ')}==axioms,'Proof axiom sets')
overview105=text105.splitlines()
m105=len(mods105)
require(sorted(row.split()[0] for row in overview105[:m105])==sorted(mods105),'Environment inventory')
n105,t105=[sum(int(row.split()[i]) for row in overview105[:m105]) for i in (1,2)]
require(overview105[m105:m105+2]==[f'Supplementary modules {m105}',f'Declarations {n105}, theorem entries {t105}, other entries {n105-t105}'],'Inventory counts')
require(all(set(row.split('#[')[1][:-1].split(', '))==axioms for row in overview105[m105+2:m105+4]),'Module-wide axiom sets')
pairs105=[(s,t) for s,group in re.findall(r'^#eval followsBody +\x60(\S+) +\[(.+)\]$',audit105,re.M) for t in re.findall(r'\x60([\w.]+)',group)]
require(len(set(pairs105))==len(pairs105)==1317 and pairs105==re.findall(r'^(\S+) reaches (\S+)$',text105,re.M),'Dependency reports')
build105=(a105/'builds.log').read_text().splitlines()[1:]
require([l.split()[0] for l in build105]==mods105,'Source records')
pos105=0
for line in build105:
    mod,h1,h2,h3,h4=line.split()
    check_hash(a105/(mod+'.lean'),h1)
    marker='replaying '+mod+'\n'
    next105=proof105.index(marker,pos105)
    require(len(h2)==64 and h3==sha256(proof105[pos105:next105].encode()).hexdigest() and h4==sha256(marker.encode()).hexdigest(),'Proof log '+mod)
    pos105=next105+len(marker)
require(pos105==len(proof105),'Trailing kernel transcript')




require({('Close105.minimum','Close105.LatestRows.verified'),('Close105.minimum','L105.checkEq'),('Close105.minimum','Chain105.dualSlot'),('Close105.minimum','Pack104.readZero'),('Close105.exactGap','Close105.absent'),('Close105.seven','Checks96.seven'),('Close105.byFive','Close105.compareTwelve'),('Close105.firstCut','Proposals.Eight1763.checked')}<=set(pairs105),'Updated dependency paths')
require('bash ../seven/proofs.sh' in (a104/'proofs.sh').read_text() and '../seven/replay.py' in (a103/'run.sh').read_text(),'Reproduction route')
require('Close105.minimum' in items[0]['audit_scope'] and '6126' in items[0]['audit_scope'],'Updated arithmetic domain')
require(not set(mods105).intersection(set(mods104)|set(mods103)|set(mods96)|set(mods90)|set(modules77)|{r['module'] for r in modules}|{'FaceCycles'}),'Fresh module names')
require(n105==7993 and t105==4535,'New environment')
print('Checked',m105,'additional modules,',lines105,'lines,',len(names105),'named results and',len(pairs105),'dependency paths.')
for script,log in [('check.py','counts.log'),('propose.py','rebuilt.log')]:
    data=subprocess.check_output([sys.executable,'-B',str(a105/script)])
    require(data==(a105/log).read_bytes(),'Recomputed '+log)
require((a105/'records.log').read_text().splitlines()==['PASS 5422 records in the seven-tile table agree with the main table.','PASS 16597 archive rows, 10254 matching records, 6126 remaining keys.'],'Ordered equations')
require((a105/'regression.log').read_text().strip()=="'SevenControls.expected' depends on axioms: [propext]",'Kernel controls')
require((a105/'replayed.log').read_text().splitlines()[-1]=='PASS 198 complete disk blocks with the updated arithmetic databases.','Compiled comparisons')
print('Verified the previous arithmetic layer and all seven-tile arithmetic requests.')

a106=v/'eight'
mods106=(a106/'modules.txt').read_text().splitlines()
ref106=list(csv.DictReader((a106/'references.csv').open()))
text106=(a106/'claims.txt').read_text()
proof106=(a106/'proof.log').read_text()
audit106=(a106/'AuditEight.lean').read_text()
src106={f.stem for f in a106.glob('*.lean')}-{'AuditEight','WindowArchive','WindowControls','RunWindow'}
require(len(mods106)==len(src106)==689 and set(mods106)==src106,'Proof module list')
require(len(modules)+1+len(modules77)+len(mods90)+len(mods96)+len(mods103)+len(mods104)+len(mods105)+len(mods106)==5181,'Total modules')
seen106=set()
found106=[]
lines106=0
for mod in mods106:
    source=(a106/(mod+'.lean')).read_text()
    require((set(re.findall(r'^import (\w+)',source,re.M))&src106)<=seen106,'Build order '+mod)
    seen106.add(mod)
    require(not re.search(r'\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|opaque|leanTrustCompiler)\b',source),'Unchecked source in '+mod)
    ns=''
    for i,line in enumerate(source.splitlines(),1):
        lines106+=1
        if line.startswith('namespace '):ns=line.split()[1]
        m=re.match(r'^(?:@\[simp\] )?theorem (\S+)',line)
        if m:found106.append((mod,ns+'.'+m.group(1),i))
require(lines106==77504 and 471101+lines106==548605,'Lean source line counts')
require([(r['module'],r['theorem'],int(r['line'])) for r in ref106]==found106,'Names and locations')
require(all(r['study_items'] in {'01.01'} for r in ref106),'Science index')
names106=[t for m,t,i in found106]
require(len(set(names106))==len(found106)==3469 and set(names106).isdisjoint(set(names105)|set(names104)|set(names103)|set(names96)|set(names90)|set(names77)|set(names)|{r['theorem'] for r in tab70}),'Unique names')
require(names106==re.findall(r'^#check (.+)$',audit106,re.M)==re.findall(r'^#print axioms (.+)$',audit106,re.M),'Type and axiom requests')
require(names106==re.findall(r"^'(.+?)' (?:depends on axioms|does not depend on any axioms)",text106,re.M),'Individual axiom reports')
require(mods106==re.findall(r'^replaying (\S+)$',proof106,re.M),'Kernel replays')
require(not any(x in text106+proof106 for x in ('sorryAx','leanTrustCompiler','native_decide','error:','warning:')),'Clean proof transcripts')
require({a for g in re.findall(r'depends on axioms: \[(.*?)\]',text106) for a in g.split(', ')}==axioms,'Proof axiom sets')
overview106=text106.splitlines()
m106=len(mods106)
require(sorted(row.split()[0] for row in overview106[:m106])==sorted(mods106),'Environment inventory')
n106,t106=[sum(int(row.split()[i]) for row in overview106[:m106]) for i in (1,2)]
require(overview106[m106:m106+2]==[f'Supplementary modules {m106}',f'Declarations {n106}, theorem entries {t106}, other entries {n106-t106}'],'Inventory counts')
require(all(set(row.split('#[')[1][:-1].split(', '))==axioms for row in overview106[m106+2:m106+4]),'Module-wide axiom sets')
pairs106=[(s,t) for s,group in re.findall(r'^#eval followsBody +\x60(\S+) +\[(.+)\]$',audit106,re.M) for t in re.findall(r'\x60([\w.]+)',group)]
require(len(set(pairs106))==len(pairs106)==1875 and pairs106==re.findall(r'^(\S+) reaches (\S+)$',text106,re.M),'Dependency reports')
build106=(a106/'builds.log').read_text().splitlines()[1:]
require([l.split()[0] for l in build106]==mods106,'Source records')
pos106=0
for line in build106:
    mod,h1,h2,h3,h4=line.split()
    check_hash(a106/(mod+'.lean'),h1)
    marker='replaying '+mod+'\n'
    next106=proof106.index(marker,pos106)
    require(len(h2)==64 and h3==sha256(proof106[pos106:next106].encode()).hexdigest() and h4==sha256(marker.encode()).hexdigest(),'Proof log '+mod)
    pos106=next106+len(marker)
require(pos106==len(proof106),'Trailing kernel transcript')





require({('Filter106.minimum','Filter106.NewEight.verified'),('Filter106.minimum','Filter106.leafIff'),('Filter106.minimum','Filter106.catalogIff'),('Filter106.byGroup','Filter106.Regions.partition'),('Filter106.exactGap','Filter106.distinct'),('Filter106.pointwise','Filter106.Matched013.verified'),('Filter106.pairKeys','Filter106.Matched000.uses'),('Filter106.matchDisk','Filter106.trimSupply')} <=set(pairs106),'Eight-tile proof dependencies')
require('bash ../eight/proofs.sh' in (a105/'proofs.sh').read_text() and '../eight/replay.py' in (a103/'run.sh').read_text() and 'RunWindow' in (a103/'run.sh').read_text(),'Reproduction route')
require('Filter106.minimum' in items[0]['audit_scope'] and '4375' in items[0]['audit_scope'],'Updated arithmetic domain')
require(not set(mods106).intersection(set(mods105)|set(mods104)|set(mods103)|set(mods96)|set(mods90)|set(modules77)|{r['module'] for r in modules}|{'FaceCycles'}),'Unique module names')
require(n106==12006 and t106==6851,'New environment')
print('Checked',m106,'additional modules,',lines106,'lines,',len(names106),'named results and',len(pairs106),'dependency paths.')
for script,log in [('check.py','counts.log'),('rebuild_plans.py','rebuilt.log')]:
    data=subprocess.check_output([sys.executable,'-B',str(a106/script)])
    require(data==(a106/log).read_bytes(),'Recomputed '+log)
require((a106/'records.log').read_text().splitlines()==['PASS 5422 records in the seven-tile table agree with the main table.','PASS 16597 archive rows, 12005 matching records, 4375 remaining keys.'],'Archive comparison')
require((a106/'regression.log').read_text().splitlines()==["'Controls106.expected' depends on axioms: [propext, Quot.sound]","'Controls106.malformed' depends on axioms: [propext]","'Controls106.residues' depends on axioms: [propext]"],'Kernel controls')
c106=(a106/'replayed.log').read_text().splitlines()
require(len(c106)==7 and c106[-1]=='PASS 198 complete disk blocks and all masked area tickets.','Compiled comparison')
for row,first in zip([c106[2],c106[5]],['7 area and visits, all / retained 4388 4388 4459 4459 windows','8 area and visits, all / retained 35997 26766 36893 27469 windows']):
    require(row.startswith(first+' ') and row[0]+' independent windows '+row.split()[-1] in (a106/'counts.log').read_text().splitlines(),'Restricted database replay '+row[0])
require(len(list(csv.DictReader((a106/'pending.csv').open())))==4375,'Outstanding keys')
q106=list(csv.DictReader((a106/'regions.csv').open()))
require(len(q106)==180 and sum(int(r['missing_keys'])>0 for r in q106)==35 and sum(int(r['missing_keys']) for r in q106)==4375,'Regional partition')
print('The 5181 proof modules contain 548605 source lines. All 1304 seven-tile keys and 10681 eight-tile keys are covered. The minimum theorem remains conditional.')

print('The index contains 87 complete items and 35 unfinished items. Run verification/verify.sh to repeat the proofs.')
