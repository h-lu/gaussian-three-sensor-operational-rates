#!/usr/bin/env python3
"""Exact rational regressions for the linear algebra and price arguments.

A support is parameterized by a list of three reading matrices and a target
matrix.  Space data are computed in two ways, by supported changes and by
quotienting out the target kernel.  All computations are over Q.  This is a
finite check of examples, not an enumeration of arbitrary systems.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from dataclasses import dataclass
from itertools import combinations, permutations
from random import Random
import sympy as sy

I = (0,1,2)
EDGES = tuple(combinations(I,2))
TYPES = tuple(s for k in (1,2,3) for s in combinations(I,k))
R = sy.Rational
T = sy.symbols('t')
STATS = Counter()

def hcat(*m):
    return sy.Matrix.hstack(*m)

def vcat(*m):
    return sy.Matrix.vstack(*m)

def basis(m):
    return m[:,list(m.rref()[1])]

def ker(m):
    cols = m.nullspace()
    return hcat(*cols) if cols else sy.zeros(m.cols,0)

def ann(m):
    return ker(m.T).T

def add(*spaces):
    return basis(hcat(*spaces))

def meet(*spaces):
    return ker(vcat(*(ann(a) for a in spaces)))

def complement(large,small):
    indices = hcat(small,large).rref()[1]
    assert len(indices)==large.cols, "not an inclusion"
    return large[:,[i-small.cols for i in indices if i>=small.cols]]

def equal(a,b):
    return a.shape==b.shape and add(a,b).cols==a.cols

def line(k,s,t):
    return vcat(s*sy.eye(k),t*sy.eye(k))

def K0(single):
    k=single[0].rows
    return add(*(line(k,1 if i!=1 else 0,1 if i!=0 else 0)*single[i] for i in I))

@dataclass
class Data:
    k: int
    single: list
    pair: dict
    K: object

def projection(data,edge):
    k,M=data.k,data.K
    first,second=M[:k,:],M[k:,:]
    return basis({(0,2):first,(1,2):second,(0,1):first-second}[edge])

def direct(readings,F):
    """Compute cuts and K without graph, decomposition or generator data."""
    n,k=F.cols,F.rows
    single=[basis(F*ker(vcat(*(readings[j] for j in I if j!=i)))) for i in I]
    pair={e:basis(F*ker(readings[3-sum(e)])) for e in EDGES}
    r1,r2,r3=readings
    test=vcat(hcat(r2,sy.zeros(r2.rows,n)),
              hcat(sy.zeros(r1.rows,n),r1), hcat(r3,-r3))
    K=basis(sy.diag(F,F)*ker(test))
    return Data(k,single,pair,K)

def representative(data):
    """Implement a minimal support using private, cycle and repeated inputs."""
    k=data.k
    targets=[]
    rows=[[] for i in I]
    def repeated(subset,cols):
        start=len(targets)
        targets.extend(cols.columnspace())
        for i in subset:
            rows[i].extend((a,) for a in range(start,len(targets)))
    for i in I:
        repeated((i,),data.single[i])
    for col in complement(data.K,K0(data.single)).columnspace():
        n=len(targets)
        targets.extend([col[:k,:],col[k:,:]])
        rows[0].append((n,))
        rows[1].append((n+1,))
        rows[2].append((n,n+1))
    for e in EDGES:
        repeated(e,complement(data.pair[e],projection(data,e)))
    repeated(I,complement(sy.eye(k),add(*data.pair.values())))
    n=len(targets)
    F=hcat(*targets) if targets else sy.zeros(k,0)
    readings=[]
    for r in rows:
        m=sy.zeros(len(r),n)
        for i,subset in enumerate(r):
            for j in subset:
                m[i,j]=1
        readings.append(m)
    assert F.rank()==k and vcat(*readings).rank()==n
    assert n<=4*k and all(x.rows<=2*k for x in readings)
    expected=sum(x.cols for x in data.single)+2*(data.K.cols-K0(data.single).cols)
    expected+=sum(data.pair[e].cols-projection(data,e).cols for e in EDGES)
    expected+=k-add(*data.pair.values()).cols
    assert expected==n
    return readings,F

def check_data(data):
    readings,F=representative(data)
    d=direct(readings,F)
    assert equal(d.K,data.K)
    assert all(equal(d.single[i],data.single[i]) for i in I)
    assert all(equal(d.pair[e],data.pair[e]) for e in EDGES)
    STATS['minimal support round trips']+=1
    return readings,F

def roots_for_rank(A,B):
    """A pencil with n columns attains generic rank at some 0,...,n.
    All exceptional rational ratios are roots of one such nonzero minor.
    """
    best=-1
    for j in range(A.cols+1):
        M=A+j*B
        cols=list(M.rref()[1])
        if len(cols)>best:
            best=len(cols)
            ix=cols
            iy=list(M[:,cols].T.rref()[1])
    if best<=0:
        return set()
    minor=sy.Poly((A+T*B).extract(iy,ix).det(),T,domain=sy.QQ)
    assert not minor.is_zero
    return set(minor.ground_roots())

def invariants(data,slope):
    k=data.k
    sing,pair,K=data.single,data.pair,data.K
    P=meet(*sing)
    C=meet(*pair.values())
    Kperp=ann(K)
    def Z(s,t):
        return ker(Kperp*line(k,s,t))
    Zco=[Z(1,0),Z(0,1),Z(1,1)]
    J=meet(*Zco[:2])
    A=Z(1,slope)
    difference=basis(K[k:,:]-slope*K[:k,:])
    r=A.cols-meet(A,difference).cols
    c,f,tau,mu=C.cols,J.cols,P.cols,A.cols
    assert meet(P,J).cols==tau and meet(A,C).cols==mu and meet(A,J).cols==f
    h=2*mu-c-f
    d0=add(J,*(meet(a,C) for a in sing))
    rmax=mu-meet(A,d0).cols
    assert max(0,h)<=r<=rmax<=mu-f
    # Recompute the prescribed extension map on the nonprivate quotient.
    E=[meet(x,C) for x in sing]
    pi=ann(A)
    ell=[-1/slope,0,1/(1-slope)]
    dom=hcat(J,*E)
    image=hcat(sy.zeros(pi.rows,J.cols),*(ell[i]*pi*E[i] for i in I))
    assert (image*ker(dom)).is_zero_matrix
    assert (image*ker(pi*dom)).rank()==mu-f-rmax
    STATS['flag tests']+=1
    roots=roots_for_rank(Kperp[:,:k]*C,Kperp[:,k:]*C)
    lines=[(1,t) for t in sorted(roots|{R(j) for j in range(-2,4)}|{R(1,2),slope})]+[(0,1)]
    mus={p:meet(C,Z(*p)).cols for p in lines}
    coord=[(1,0),(0,1),(1,1)]
    mout=max([R(c+f,2)]+[mus[p] for p in coord])
    minn=max(mout,max(mus.values()))
    assert sum(2*m>c+f for m in mus.values())<=1
    a100=[x.cols for x in sing]
    a110={e:pair[e].cols+meet(sing[e[0]],sing[e[1]]).cols for e in EDGES}
    a211=[]
    for i in I:
        A1=meet(*(pair[e] for e in EDGES if i in e)).cols+meet(sing[i],J).cols
        A2=Zco[i].cols+meet(sing[i],C).cols
        if h>=0:
            assert A1>=A2
        a211.append(k+tau+max(A1,A2))
    chi=m0=j=None
    if slope==-1:
        D=ker(hcat(*sing))
        p=0
        pcols=[]
        for x in sing:
            pcols.append(x*D[p:p+x.cols,:])
            p+=x.cols
        L0=basis(pcols[0]-pcols[1])
        assert L0.cols==D.cols-tau and meet(A,L0).cols==L0.cols
        j=mu-meet(A,add(*pcols)).cols
        m0=mu-L0.cols
        chi=2*m0-j
    rows=(a100,a110,a211,k+tau+mout,k+tau+minn)
    return dict(k=k,C=C,J=J,A=A,c=c,f=f,tau=tau,mu=mu,h=h,r=r,rmax=rmax,slope=slope,
                chi=chi,m0=m0,j0=j,mus=mus,rows=rows)

def graph_and_prices(readings,F,inv,full=True):
    """Recover saving ranks from graph equations. Check the two LP projections."""
    test_observation_space(readings,F,inv)
    mats=vcat(*readings)
    assert mats.rank()==F.cols and F.rank()==F.rows
    P=ann(mats*ker(F))
    D=ann(P*mats)
    Q=D.rows
    U=[]
    p=0
    for x in readings:
        U.append(basis(P[:,p:p+x.rows]))
        p+=x.rows
    n=[u.cols for u in U]
    N=ker(hcat(*U))
    p=0
    nu=[]
    for i in I:
        nu.append(U[i]*N[p:p+n[i],:])
        p+=n[i]
    assert (nu[0]+nu[1]+nu[2]).is_zero_matrix
    Cij={e:meet(U[e[0]],U[e[1]]) for e in EDGES}
    H=add(*Cij.values())
    DH=basis(D*H)
    q=DH.cols
    q0=(D*meet(*U)).rank()
    Nplus=add(*nu)
    plane=basis(D*Nplus)
    ell=plane.cols-q
    lines={p:basis(D*(p[0]*nu[0]+p[1]*nu[1])) for p in inv['mus']}
    e={p:add(x,DH).cols-q for p,x in lines.items()}
    for p in lines:
        assert ell-2*e[p]==2*inv['mus'][p]-inv['c']-inv['f']
        STATS['pencil identities']+=1
    check_changes(U,nu,D,Cij,DH,inv['slope'],e[(1,inv['slope'])])
    v=[(D*x).rank() for x in U]
    kap=[(D*x).rank() for x in nu]
    qi=[(D*add(*(Cij[x] for x in EDGES if i in x))).rank() for i in I]
    gi=[add(D*U[i],DH).cols for i in I]
    wi=[add(D*U[i],plane).cols for i in I]
    a100,a110,a211,tot0,tot1=inv['rows']
    assert all(a100[i]==n[i]-v[i] for i in I)
    assert all(a110[i,j]==n[i]+n[j]-Q-(D*Cij[i,j]).rank() for i,j in EDGES)
    for i in I:
        assert a211[i]==sum(n)+n[i]-Q-q0-min(wi[i]+qi[i],gi[i]+kap[i])
    coord=[(1,0),(0,1),(1,1)]
    for allowed,tot in [(coord,tot0),(list(lines),tot1)]:
        twice_t=min([ell]+[2*e[p] for p in allowed])
        assert 2*tot==2*(sum(n)-Q-q-q0)-twice_t
        STATS['row conversions']+=1
        if full:
            check_weights(U,D,lines,allowed,plane,n,twice_t,wi,gi,kap,qi,
                          a100,a110,a211,tot)


def check_changes(U,nu,D,Cij,DH,slope,e):
    """Check the projections used to complete independent changes at a pair.

    All subspaces other than the pair-cancellation copies are represented in
    graph coordinates. The zero-target support N has the joint basis 'nu'.
    """
    DN=[basis(D*x) for x in nu]
    O=meet(*DN)
    t=[add(x,DH).cols-x.cols for x in DN]
    cut=ann(O)*D
    reduced={pair:basis(x*ker(cut*x)) for pair,x in Cij.items()}
    ends=[tuple(i for i in I if i!=j) for j in I]
    for i in I:
        edge=ends[i]
        assert (D*Cij[edge]).rank()-(D*reduced[edge]).rank()==t[i]
        assert (D*add(*(Cij[x] for x in EDGES if i in x))).rank()==(
            (D*add(*(reduced[x] for x in EDGES if i in x))).rank()+sum(t)-t[i])
    small=basis(D*add(*reduced.values()))
    assert equal(small,meet(DH,O)) and small.cols==DH.cols-sum(t)
    Ns=ker(vcat(ann(DH)*D*(nu[0]+slope*nu[1]),*(cut*x for x in nu)))
    assert nu[0].cols-Ns.cols==e+sum(t)
    full_N=vcat(*nu)
    sub_N=full_N*Ns
    def pairs(family):
        cols=[]
        for (i,j),x in family.items():
            blocks=[sy.zeros(u.rows,x.cols) for u in U]
            blocks[i]=x
            blocks[j]=-x
            cols.append(vcat(*blocks))
        return add(*cols)
    KH=pairs(Cij)
    sub_KH=pairs(reduced)
    assert equal(meet(KH,sub_N),sub_KH)
    assert KH.cols==sub_KH.cols+sum(t)
    quotient_dim=sub_N.cols-sub_KH.cols
    c=(-slope,1,slope-1)
    project=ann(DH)*D
    for i in I:
        H_i=add(*(reduced[x] for x in EDGES if i in x))
        W_i=basis(nu[i]*Ns)
        assert W_i.cols-H_i.cols==quotient_dim
        assert (ann(W_i)*H_i).is_zero_matrix
        assert (project*(nu[i]-c[i]*nu[1])*Ns).is_zero_matrix
        assert (cut*W_i).is_zero_matrix
        for j in I:
            if i!=j:
                assert (ann(DN[j])*D*W_i).is_zero_matrix
    STATS['completion and projection tests']+=1
    if sum(t):
        STATS['nonzero codimension from pair exclusions']+=1


def check_weights(U,D,lines,allowed,plane,n,twice_t,wi,gi,kap,qi,
                  a100,a110,a211,tot):
    """On each price cone verify all 128 subsets and all rational line ranks.

    When no singleton is present the noncoordinate line image contains DH.
    With a singleton every noncoordinate line fills its sum with the plane.
    Thus the computed representatives of the rank minima suffice.
    """
    DS=[basis(D*meet(*(U[i] for i in s))) for s in TYPES]
    spaces=[sy.zeros(D.rows,0)]
    dims=[]
    cache={}
    for m in range(128):
        if m:
            j=(m&-m).bit_length()-1
            spaces.append(add(spaces[m-(1<<j)],DS[j]))
        x=spaces[m]
        key=sy.ImmutableMatrix(x.T.rref()[0])
        if key not in cache:
            cache[key]=(x.cols,min(add(x,lines[l]).cols for l in allowed),add(x,plane).cols)
        dims.append(cache[key])
    for i,j,l in permutations(I):
        for x,y,z in [(6,3,2),(5,3,2),(4,3,2),(1,1,1),(1,0,0),(2,2,0)]:
            p=[0]*3
            p[i],p[j],p[l]=x,y,z
            u=2*min(wi[i]-gi[i],kap[i]-qi[i])
            if x<y+z:
                u=max(u,twice_t)
            rank=[min(2*m0,2*m1-u,2*m2-2*u) for m0,m1,m2 in dims]
            assert u>=0 and rank[0]==0
            order=sorted(range(7),key=lambda j:-sum(p[a] for a in TYPES[j]))
            weight=[0]*7
            prefix=0
            for s in order:
                nxt=prefix+(1<<s)
                weight[s]=rank[nxt]-rank[prefix]
                prefix=nxt
            assert min(weight)>=0
            sums=[0]
            for m in range(1,128):
                s=(m&-m).bit_length()-1
                sums.append(sums[m-(1<<s)]+weight[s])
                assert sums[m]<=rank[m]
            a=[2*n[i]-u-sum(weight[j] for j in range(7) if i in TYPES[j]) for i in I]
            assert all(a[i]>=2*a100[i] and sum(a)+a[i]>=2*a211[i] for i in I)
            assert all(a[i]+a[j]>=2*a110[i,j] for i,j in EDGES)
            assert sum(a)>=2*tot
            optimum=(max(x-y-z,0)*a100[i]+(y-z)*a110[tuple(sorted((i,j)))]
                     +min(z,x-y)*a211[i]+max(y+z-x,0)*tot)
            assert sum(a[i]*p[i] for i in I)==2*optimum
            STATS['greedy optima with full subset checks']+=1

def create(k,single,pair,J,A,slope,extras):
    """Test all prefixes of the prescribed marking directions."""
    K=add(K0(single),sy.diag(J,J),line(k,1,slope)*A)
    for n in range(len(extras)+1):
        data=Data(k,single,pair,K)
        inv=invariants(data,slope)
        assert equal(inv['J'],J) and equal(inv['A'],A)
        assert inv['r']==inv['rmax']-n
        if n<len(extras):
            x,z=extras[n]
            K=add(K,vcat(x,slope*x+z))
    return data,inv

def catalogue(slope):
    """The labelled list. Assignments of full subspaces use local bases."""
    E=sy.eye
    def empty(k):
        return sy.zeros(k,0)
    def blank(k):
        return [empty(k) for i in I]
    def full(k):
        return {e:E(k) for e in EDGES}
    def inside(k,single,J,A,extras=()):
        return create(k,single,full(k),J,A,slope,extras)
    def outer(k,single,pair):
        return create(k,single,pair,empty(k),empty(k),slope,[])
    def standard(subset):
        return [E(1) if i in subset else empty(1) for i in I]
    def triple():
        return [E(2)[:,0],E(2)[:,1],sy.ones(2,1)]
    def wline(subset):
        return inside(1,standard(subset),empty(1),empty(1))
    def plane(k):
        x,y,u=E(k)[:,0],E(k)[:,1],E(k)[:,2]
        return [x,y,x+y+u]

    yield 'outside-none',outer(1,blank(1),{e:empty(1) for e in EDGES})
    for edge in EDGES:
        yield 'outside-edge'+str(edge),outer(1,blank(1),{e:E(1) if e==edge else empty(1) for e in EDGES})
    for i in I:
        for mode in [(),(i,)]:
            yield 'outside-incident'+str((i,mode)),outer(1,standard(mode),{e:E(1) if i in e else empty(1) for e in EDGES})
    yield 'outside-plane',outer(2,blank(2),dict(zip(EDGES,triple())))

    for a in ((),)+TYPES:
        yield 'J-line'+str(a),inside(1,standard(a),E(1),E(1))
    yield 'J-plane',inside(2,triple(),E(2),E(2))

    yield 'W-none',wline(())
    for i in I:
        yield 'exclusive'+str(i),wline((i,))
    ell=(-1/slope,R(0),1/(1-slope))
    for edge in EDGES:
        yield 'two'+str(edge),inside(2,[sy.Matrix([1,ell[i]]) if i in edge else empty(2) for i in I],
                                       empty(2),E(2)[:,1])
    yield 'plane',inside(3,plane(3),empty(3),E(3)[:,2])
    yield 'common-free',inside(2,[sy.Matrix([1,t]) for t in ell],empty(2),E(2)[:,1])
    yield 'common-attached',inside(3,[sy.Matrix([1,t,int(i==2)]) for i,t in enumerate(ell)],
                                     E(3)[:,2],E(3)[:,1:])
    yield 'pure-U',inside(1,blank(1),empty(1),E(1))

    yield 'mark-none',inside(2,blank(2),empty(2),E(2)[:,1],[(E(2)[:,0],E(2)[:,1])])
    yield 'mark-plane',inside(4,plane(4),empty(4),E(4)[:,2:],[(E(4)[:,0],E(4)[:,3])])
    for a in TYPES:
        k=len(a)+1
        sing=[E(k)[:,a.index(i)] if i in a else empty(k) for i in I]
        yield 'mark-line'+str(a),inside(k,sing,empty(k),E(k)[:,-1],
                                        [(E(k)[:,:-1]*sy.ones(k-1,1),E(k)[:,-1])])
    m=E(5)
    yield 'mark-sum-zero',inside(5,[m[:,i] for i in I],empty(5),m[:,3:],
                                 [(m[:,0]-m[:,2],m[:,3]),(m[:,1]-m[:,2],m[:,4])])


def product(systems):
    return ([sy.diag(*(rs[i] for rs,F in systems)) for i in I],
            sy.diag(*(F for rs,F in systems)))

def six_examples(slope):
    x,y,z,w=sy.eye(4).tolist()
    x,y,z,w=(sy.Matrix([a]) for a in (x,y,z,w))
    z3=sy.eye(3)
    kx,ky,kz=(z3[i,:] for i in I)
    scalar=([sy.Matrix([[1,0]]),sy.Matrix([[0,1]]),sy.Matrix([[1,1]])],
            sy.Matrix([[1,slope]]))
    jordan=([vcat(x,y),vcat(z,w),vcat(x+z,y+w)],vcat(x+slope*z+w,y+slope*w))
    both=([vcat(x,y),vcat(z,w),vcat(x+z,y+w)],x+w)
    priv=([kx,ky,kz],kx+ky+kz)
    edges=([vcat(kx,ky),vcat(kx,kz),vcat(ky,kz)],kx+ky+kz)
    common=([sy.eye(1) for i in I],sy.eye(1))
    bases=(scalar,jordan,both,priv,edges,common)
    for multiplicities in [(1,0,0,0,0,0),(2,1,1,1,1,1),(3,0,0,1,2,0),
                           (2,1,0,0,0,2),(1,2,1,0,0,1)]:
        readings,F=product([s for s,n in zip(bases,multiplicities) for _ in range(n)])
        data=direct(readings,F)
        inv=invariants(data,slope)
        a,b,c,d,e,f=multiplicities
        expected=(a+2*b+c+d+e+f,a+2*b+c+d+e,c+d,a+b+c+d,d,a,a-e)
        assert tuple(inv[m] for m in ['k','c','f','mu','tau','r','h'])==expected
        check_data(data)
        graph_and_prices(readings,F,inv)
        STATS['six-type products']+=1

def twins(H,L):
    n=H+2*L
    unit=sy.eye(2*n+3*L)
    X=unit[:n,:]
    Y=unit[n:2*n,:]
    A=[unit[2*n+i*L:2*n+(i+1)*L,:] for i in I]
    readings=[vcat(X,A[0]),vcat(Y,A[1]),vcat(X+Y,A[2])]
    demand=X+sy.diag(-sy.eye(H+L),3*sy.eye(L))*Y
    F1=vcat(demand,*A)
    F2=vcat(demand,Y[H:H+L,:]-Y[H+L:,:],A[0]-A[2],A[1]-A[2])
    for i,F in enumerate([F1,F2]):
        data=direct(readings,F)
        inv=invariants(data,R(-1))
        assert [inv[m] for m in ('mu','f','tau','c','h')]==[H+L,0,0,n,H]
        assert inv['chi']==(H+L if i==0 else H)
        assert inv['r']==(H+L if i==0 else H)
        assert inv['rows']==([L]*3,{e:n+2*L for e in EDGES},[2*n+4*L]*3,
                             R(3*n,2)+3*L,2*n+2*L)
        check_data(data)
        graph_and_prices(readings,F,inv)
    STATS['pairs on identical observations']+=1

def random_systems():
    rng=Random(291226)
    def matrix(k,n):
        return sy.Matrix(k,n,[rng.choice([-2,-1,0,0,0,1,2]) for _ in range(k*n)])
    for case in range(72):
        n=rng.randrange(1,9)
        while True:
            readings=[basis(matrix(rng.randrange(0,n+1),n).T).T for _ in I]
            if vcat(*readings).rank()==n:
                break
        F=basis(matrix(rng.randrange(0,n+1),n).T).T
        data=direct(readings,F)
        slope=rng.choice((R(-1),R(3),R(1,2),R(4,3)))
        inv=invariants(data,slope)
        minimal=minrel(data,inv,slope)
        assert minimal['r']==inv['rmax'] and inv['r']<=minimal['r']
        if inv['h']>0:
            assert inv['rows']==minimal['rows']
        check_data(data)
        graph_and_prices(readings,F,inv)
        STATS['seeded small supports']+=1
        if F.rows==0:
            STATS['zero target cases']+=1
        if any(m.rows==0 for m in readings):
            STATS['vanishing reading cases']+=1

def minrel(data,inv,slope):
    small,summary=create(data.k,data.single,data.pair,inv['J'],inv['A'],slope,())
    assert (ann(data.K)*small.K).is_zero_matrix
    return summary

def test_rank_interval(slope):
    # Nonzero private rank in C/J. One pair of lifted lines forces a
    # direction, leaving an injective extension between the free parts.
    for v,w in ((1,2),(2,1),(3,3),(5,3),(3,5)):
        k=v+w
        unit=sy.eye(k)
        A=unit[:,w:]
        single=[unit[:,0]-unit[:,w]/slope,unit[:,0],sy.zeros(k,0)]
        pair={edge:unit for edge in EDGES}
        new=[(unit[:,j],unit[:,w+j]) for j in range(1,min(v,w))]
        for count in range(len(new)+1):
            data,inv=create(k,single,pair,sy.zeros(k,0),A,slope,new[:count])
            assert inv['rmax']==v-1 and inv['r']==v-1-count
            assert inv['h']==v-w
            check_data(data)
            STATS['prescribed rank interval values']+=1


def test_observation_space(readings,F,inv):
    """Recover G_lambda directly as the image of local maps to one cycle."""
    n,k=F.cols,F.rows
    obs=[basis(m.T) for m in readings]
    repeated=add(*(meet(obs[i],obs[j]) for i,j in EDGES))
    private=[n-add(*(obs[j] for j in I if j!=i)).cols for i in I]
    cycles,rem=divmod(n-repeated.cols-sum(private),2)
    assert rem==0 and cycles>=0
    g=repeated.cols+cycles
    lhs=hcat(obs[0],obs[1],-obs[2])
    output=hcat(obs[0],inv['slope']*obs[1],sy.zeros(n,obs[2].cols))
    G=basis(output*ker(lhs))
    assert G.cols==g and (ann(G)*repeated).is_zero_matrix
    r,h=inv['r'],inv['h']
    cap=min(cycles,k,n-k)
    assert max(0,h)<=r<=cap
    assert 0<=2*(inv['rows'][4]-inv['rows'][3])<=cap
    d=meet(F.T,G).cols
    assert r<=d and r<=n-add(F.T,G).cols
    assert d*(n-k-g+d)>=r*(r+abs(n-k-g))
    STATS['observation and incidence tests']+=1
    if inv['slope']==-1:
        t,u=inv['j0'],inv['m0']-inv['j0']
        assert t>=r and 0<=u<=min(private)
        assert t+u<=cycles and t+2*u<=k and t+3*u<=n-k
        assert t+2*u==inv['chi']
        STATS['harmonic rank constraints']+=1
    return cycles,private


def fixed_observations():
    """For each listed support, exercise every k, gap and harmonic pair."""
    cases=[(0,(0,0,0),()), (0,(1,0,0),((0,1),)),
           (1,(0,0,0),()), (2,(1,0,1),((0,2),I)),
           (3,(1,1,1),()), (3,(2,2,2),((1,2),))]
    for cycles,private,repeated in cases:
        n=2*cycles+sum(private)+len(repeated)
        unit=sy.eye(n)
        x,y=unit[:cycles,:],unit[cycles:2*cycles,:]
        p=2*cycles
        local=[]
        for count in private:
            local.append(unit[p:p+count,:])
            p+=count
        other=unit[p:,:]
        readings=[vcat(m,local[i],other[[a for a,s in enumerate(repeated) if i in s],:])
                  for i,m in enumerate((x,y,x+y))]
        assert vcat(*readings).rank()==n
        def target(k,t,u,slope):
            rows=[x[:t,:]+slope*y[:t,:]]
            for a in range(u):
                rows.extend([x[t+a,:]-y[t+a,:]+local[0][a,:]-local[2][a,:],
                             local[1][a,:]-local[2][a,:]])
            unfilled=k-t-2*u
            free=vcat(x[t+u:,:],y[t+u:,:],*(m[u:,:] for m in local),other)
            assert 0<=unfilled<=free.rows
            F=vcat(*rows,free[:unfilled,:])
            assert F.rank()==F.rows==k
            inv=invariants(direct(readings,F),slope)
            assert test_observation_space(readings,F,inv)==(cycles,list(private))
            assert inv['h']==inv['r']==2*(inv['rows'][4]-inv['rows'][3])==t
            if slope==-1:
                assert (inv['j0'],inv['m0'])==(t,t+u)
        for k in range(n+1):
            maximum=min(cycles,k,n-k)
            for t in range(maximum+1):
                target(k,t,0,R(3))
                STATS['prescribed observation gaps']+=1
                if not t:
                    continue
                for u in range(1+min(cycles-t,min(private),(k-t)//2,(n-k-t)//3)):
                    target(k,t,u,R(-1))
                    STATS['prescribed harmonic pairs']+=1
                    if u:
                        STATS['mixed harmonic pairs with positive second entry']+=1


def serialize(slope, index, name, readings, F, inv):
    """Exact matrices. Coefficients are rational strings, dimensions integers."""
    def matrix(m):
        return [[str(x) for x in row] for row in m.tolist()]

    a100,a110,a211,out,inner=inv["rows"]
    record={
        "coefficient": str(slope),
        "index": index,
        "label": name,
        "parameters": F.cols,
        "readings": [matrix(m) for m in readings],
        "target": matrix(F),
        "dimensions": {s:int(inv[s]) for s in ("k","c","f","mu","tau","r","rmax","h")},
        "rows": {
            "100": [int(x) for x in a100],
            "110": [int(a110[e]) for e in EDGES],
            "211": [int(x) for x in a211],
            "111_outer": str(out),
            "111_inner": str(inner),
        }
    }
    if inv["chi"] is not None:
        record["dimensions"]["chi"]=int(inv["chi"])
    string=json.dumps(record,separators=(",",":"),sort_keys=True)
    # Check the exact serialized representation, including zero readings.
    raw=json.loads(string)
    def parse(rows):
        return sy.Matrix(len(rows),raw["parameters"],[R(x) for row in rows for x in row])
    assert parse(raw["target"])==F
    assert [parse(m) for m in raw["readings"]]==readings
    return string


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--examples",type=Path,help="Export the 123 exact catalogue realizations.")
    options=parser.parse_args()
    tables=[]
    for slope in [R(-1),R(3),R(2,3)]:
        recipes=list(catalogue(slope))
        signs=Counter()
        assert len(recipes)==len({label for label,item in recipes})==41
        for index,(label,(data,inv)) in enumerate(recipes,1):
            assert data.k<=5
            signs[inv['h']]+=1
            readings,F=check_data(data)
            assert F.cols<=20
            tables.append(serialize(slope,index,label,readings,F,inv))
            graph_and_prices(readings,F,inv)
        assert dict(signs)=={0:30,-1:9,-2:1,1:1}
        print(f"PASS 41 labelled inputs at {slope}. Signed counts {dict(sorted(signs.items()))}")
        six_examples(slope)
        test_rank_interval(slope)
    for H,L in ((1,1),(1,2),(2,2),(3,1)):
        twins(H,L)
    random_systems()
    fixed_observations()
    assert len(tables)==123
    if options.examples:
        options.examples.write_text("\n".join(tables)+"\n")
    print("PASS exact catalogue matrix serialization and parsing = 123")
    for key,count in sorted(STATS.items()):
        print(f"PASS {key} = {count}")
    print("Exact arithmetic on the stated systems only. No coding optimality inferred by search.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python -O")
    main()
