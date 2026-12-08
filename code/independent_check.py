"""Independent verification (does not import the main DP).

Method 1: brute-force enumeration of all minimum dominating sets (small trees).
Method 2: full domination polynomial D(T;x)=sum_k d_k x^k of a tree, computed by a
          separate polynomial DP; gamma = least k with d_k>0 and zeta = d_gamma.
"""
import itertools, sys

def cbt(h):
    N=2**(h+1)-1
    adj={i:[] for i in range(N)}
    for i in range(1,N):
        p=(i-1)//2; adj[i].append(p); adj[p].append(i)
    return adj

def delete(adj,X):
    return {v:[w for w in adj[v] if w not in X] for v in adj if v not in X}

def brute(adj):
    V=sorted(adj); n=len(V)
    closed={v:set(adj[v])|{v} for v in V}
    for k in range(1,n+1):
        sets=[S for S in itertools.combinations(V,k) if set().union(*(closed[v] for v in S))==set(V)]
        if sets: return k,sets

# polynomials as lists of ints (index = number of chosen vertices)
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b):
    r=[0]*max(len(a),len(b))
    for i,x in enumerate(a): r[i]+=x
    for i,x in enumerate(b): r[i]+=x
    return r
def psub(a,b): return padd(a,[-y for y in b])

def dompoly(adj,root=0):
    # IN: v chosen. OUTD: v not chosen, dominated by a chosen child. OUTU: v not chosen, no chosen child.
    par={root:None}; order=[root]
    for v in order:
        for w in adj[v]:
            if w!=par[v]: par[w]=v; order.append(w)
    P={}
    for v in reversed(order):
        ch=[w for w in adj[v] if w!=par[v]]
        IN=[0,1]; NOTIN_ALL=[1]; NOTIN_NONE=[1]
        for w in ch:
            i,d,u=P[w]
            IN=pmul(IN,padd(padd(i,d),u))          # child may be undominated: v covers it
            NOTIN_ALL=pmul(NOTIN_ALL,padd(i,d))     # child must be dominated within its subtree
            NOTIN_NONE=pmul(NOTIN_NONE,d)
        P[v]=(IN,psub(NOTIN_ALL,NOTIN_NONE),NOTIN_NONE)
    i,d,u=P[root]
    D=padd(i,d)
    g=next(k for k,c in enumerate(D) if c)
    return g,D[g]

if __name__=="__main__":
    out=[]
    # explicit smallest counterexample
    adj=cbt(2); X={3,4}
    g0,S0=brute(adj); g1,S1=brute(delete(adj,X))
    out.append(f"T_2 (vertices 0..6, children of i are 2i+1,2i+2): gamma={g0}, minimum dominating sets={S0}")
    out.append(f"T_2 - {{3,4}}: gamma={g1}, minimum dominating sets={S1}")
    # brute force h=4, one sibling pair
    adj=cbt(4); X={15,16}
    g0,S0=brute(adj); g1,S1=brute(delete(adj,X))
    out.append(f"brute force h=4: gamma(T_4)={g0}, zeta(T_4)={len(S0)}; gamma(T_4-{{15,16}})={g1}, zeta={len(S1)}")
    # polynomial method
    for h in range(2,11):
        adj=cbt(h); g,z=dompoly(adj)
        first=2**h-1
        X1={first,first+1}
        g1,z1=dompoly(delete(adj,X1))
        out.append(f"poly h={h}: gamma(T_h)={g} zeta(T_h)={z} | one sibling pair: gamma={g1} zeta={z1} | bound 2^0*zeta(T_h)={z} | {'VIOLATED' if z1>z else 'holds'}")
    # spread pairs at level h-9 for h=9,10
    for h in (9,10):
        adj=cbt(h); g,z=dompoly(adj)
        for k in (1,2):
            X=set()
            for r in range(2**(h-9)-1,2**(h-9)-1+k):
                v=r
                for _ in range(8): v=2*v+1
                X|={2*v+1,2*v+2}
            if k>2**(h-9): continue
            g1,z1=dompoly(delete(adj,X))
            out.append(f"poly h={h}, {k} sibling pair(s) in distinct height-9 subtrees: gamma={g1} (T_h: {g}), zeta={z1} = {z1//z} x zeta(T_h)")
    # the step "pi(D) dominates T_h" in the published proof of Theorem 11
    for h in (2,3):
        adj=cbt(h); L=set(range(2**h-1,2**(h+1)-1)); closed={v:set(adj[v])|{v} for v in adj}; bad=tot=0
        for k in range(len(L)):
            for X in itertools.combinations(sorted(L),k):
                _,S=brute(delete(adj,set(X)))
                for D in S:
                    tot+=1
                    P={(u-1)//2 if u in L else u for u in D}
                    if set().union(*(closed[v] for v in P))!=set(adj): bad+=1
        out.append(f"pi-step h={h}: over all X != L_h and all gamma-sets D of T_h-X, pi(D) fails to dominate T_h in {bad} of {tot} pairs")
    print("\n".join(out))
