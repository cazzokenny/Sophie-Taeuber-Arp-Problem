"""Read the proved quadratic rows and sign cells directly from the Lean files."""
from ast import parse, Constant, Name, UnaryOp, BinOp, Add, Sub, USub, Pow, Mult
from itertools import combinations, product
from pathlib import Path
from math import comb
import re

if not __debug__:
    raise RuntimeError('Run without -O')
src=Path(__file__).resolve().parents[1]/'src'/'Plus'
names=('P1','P2','P3','T1','T2','T3','T4','T5')
variables='sabcd'
def expression(text):
    # The input language contains only integer polynomial expressions.
    def read(t):
        if isinstance(t,Constant) and type(t.value)==int:
            return lambda x:t.value
        if isinstance(t,Name) and re.fullmatch('[sabcd]|h[0-7]',t.id):
            return lambda x:x[t.id]
        if isinstance(t,UnaryOp) and isinstance(t.op,USub):
            f=read(t.operand)
            return lambda x:-f(x)
        assert isinstance(t,BinOp)
        f,g=read(t.left),read(t.right)
        if isinstance(t.op,Add):return lambda x:f(x)+g(x)
        if isinstance(t.op,Sub):return lambda x:f(x)-g(x)
        if isinstance(t.op,Mult):return lambda x:f(x)*g(x)
        assert isinstance(t.op,Pow) and isinstance(t.right,Constant) and t.right.value==2
        return lambda x:f(x)**2
    return read(parse(text.replace('^','**'),mode='eval').body)
def coeffs(f):
    e=[tuple(int(i==j) for j in range(5)) for i in range(5)]
    d=list(map(f,e))
    return tuple(d+[f(tuple(a+b for a,b in zip(e[i],e[j])))-d[i]-d[j] for i,j in combinations(range(5),2)])
def val(q,x):
    return sum(a*b*b for a,b in zip(q,x))+sum(a*b*c for a,(b,c) in zip(q[5:],combinations(x,2)))
def catalogue():
    for name,size in zip(names,(9,11,12,10,9,10,11,9)):
        src_text=(src/('Ring65Law'+name+'.lean')).read_text()
        rows=src_text.split('Balance s k\n',1)[1].split('\n\ntheorem',1)[0]
        formula=list(map(expression,map(str.strip,rows.splitlines())))
        codes=re.findall('⟨([a-z,]+)⟩',src_text.split('def signs',1)[1].split('def branch',1)[0])
        assert len(formula)==5 and len(set(codes))==len(codes)==size
        args=re.findall(r'\(sq z\.([pqrt]) \(([^()]*)\)\)',src_text)
        assert ''.join(a for a,b in args)=='pqrt'
        labels=re.findall(r'\bh[0-7]\b',src_text.split('def quadratic',1)[1].split(':=',1)[0])
        assert len(labels)==4
        lines=list(map(expression,[b for a,b in args]))
        for code in codes:
            bits=tuple({'true':1,'false':0}[w] for w in code.split(','))
            assert len(bits)==4
            def compute(X):
                x=dict(zip(variables,X))
                x.update({h:b*f(x)**2 for h,b,f in zip(labels,bits,lines)})
                return [f(x) for f in formula]
            forms=[coeffs(lambda X:compute(X)[i]) for i in range(5)]
            assert list(map(sum,zip(*forms)))==[6]+[0]*14
            for X in ((11,3,-5,1,8),(19,-2,7,-3,-6)):
                assert [val(q,X) for q in forms]==compute(X)
            assert forms[0]==coeffs(lambda Z:(2*(Z[3]-Z[1])+(Z[4]-Z[2])*(name[0]=='T'))*(Z[4]-Z[2]))
            yield name,''.join(map(str,bits)),forms,lines
def weights(k):
    for i,j,l,m in combinations(range(1,k),4):
        yield i,j-i,l-j,m-l,k-m
if __name__=='__main__':
    assert sum(1 for _ in catalogue())==81
    print('81 sign cases from 8 Lean files. Ordered weight counts:',*[sum(1 for _ in weights(k)) for k in (10,11,13,17)])
