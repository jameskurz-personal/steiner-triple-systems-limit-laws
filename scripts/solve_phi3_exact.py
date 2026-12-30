r'''
EXACT derivation of the COMPLETE O(1/n^3) local invariant expansion Phi_3^loc(F)
for log(TD(K_n \ F) / |STS(n)|) using ALL 30 connected simple graphs on 2 <= v <= 5 vertices,
from the exact triangle-addition sum rule:
    sum_{w not in N(u) U N(v) U {u,v}} exp(Phi(F + Delta_uvw) - Phi(F)) = 1.
'''
from fractions import Fraction as Q
from itertools import combinations, permutations
from collections import Counter
import time, random

t0 = time.time()

# 1. Generate all 30 non-isomorphic connected simple graphs on 2 <= v <= 5 vertices!
def canon_graph(v, edges):
    # Canonical tuple of sorted edges over all v! permutations
    best = None
    for p in permutations(range(v)):
        mapped = tuple(sorted((min(p[a], p[b]), max(p[a], p[b])) for a, b in edges))
        if best is None or mapped < best:
            best = mapped
    return (v, best)

def is_connected(v, edges):
    if v <= 1: return True
    adj = {i: set() for i in range(v)}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    vis = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in vis:
                vis.add(w); stack.append(w)
    return len(vis) == v

def aut_size(v, edges):
    eset = set(edges)
    cnt = 0
    for p in permutations(range(v)):
        if all((min(p[a], p[b]), max(p[a], p[b])) in eset for a, b in edges):
            cnt += 1
    return cnt

conn_graphs = {}
for v in range(2, 6):
    all_e = list(combinations(range(v), 2))
    m_all = len(all_e)
    for mask in range(1, 1 << m_all):
        edges = [all_e[i] for i in range(m_all) if (mask >> i) & 1]
        if len(edges) < v - 1: continue
        if not is_connected(v, edges): continue
        c = canon_graph(v, edges)
        if c not in conn_graphs:
            conn_graphs[c] = aut_size(v, c[1])

graph_list = sorted(conn_graphs.keys(), key=lambda x: (x[0], len(x[1]), x[1]))
print(f'Generated {len(graph_list)} non-isomorphic connected graphs on 2<=v<=5 vertices in {time.time()-t0:.2f}s')
assert len(graph_list) == 30, f'Expected 30, got {len(graph_list)}'

# Fast subgraph counter for all 30 connected graphs in a small graph F (|V(F)| <= 10)
def count_all_subgraphs(V, edges):
    # edges: set of (u,v) with u < v
    adj = {x: set() for x in V}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    counts = []
    # Precompute for each (v_H, edges_H) the number of UNLABELLED copies of H in F
    # Using backtracking / vertex subsets of size v_H!
    # Wait: even faster, iterate over subsets S of V of size v_H (for |V|<=9, C(9,5)=126 subsets!),
    # compute induced edges of F on S, and match against all H of size v_H!
    # Wait: we want NON-INDUCED subgraph copies of H in F!
    # For each subset S of V of size k (2..5), let E_S be edges of F inside S.
    # For each H with v_H = k, count injections f: [k] -> S preserving edges of H, then divide by |Aut(H)|!
    V_list = list(V)
    by_v = {k: [] for k in range(2, 6)}
    for idx, (vh, eh) in enumerate(graph_list):
        by_v[vh].append((idx, eh, conn_graphs[(vh, eh)]))
    res = [0] * len(graph_list)
    for k in range(2, 6):
        h_items = by_v[k]
        for S in combinations(V_list, k):
            # Build local adjacency bitmask on 0..k-1
            local_e = set()
            for i in range(k):
                ui = S[i]
                for j in range(i + 1, k):
                    if S[j] in adj[ui]:
                        local_e.add((i, j))
            if len(local_e) < k - 1:
                continue
            # Check all permutations of S once or per H?
            # Even faster: for each H, only test if len(local_e) >= len(eh)
            for idx, eh, aut in h_items:
                if len(local_e) < len(eh):
                    continue
                cnt = 0
                for p in permutations(range(k)):
                    ok = True
                    for a, b in eh:
                        pa, pb = p[a], p[b]
                        if ((pa, pb) if pa < pb else (pb, pa)) not in local_e:
                            ok = False; break
                    if ok:
                        cnt += 1
                res[idx] += cnt // aut
    return res

# Known exact Phi_1 and Phi_2 (and known 2-comp O(1/n^3) global terms) from the triangle-addition sum rule:
#   Phi_1(F) = d2/4 - t3
#   Phi_2(F) = -m^2/3 + d3/12 + dad - 2*c4 - tri_deg + d4 - d2/2 + m/2 + 3*t3/2
#   Phi_3_glob(F) = -m*d2 + 2*m*t3 + m^2/3
def known_phi_parts(V, edges):
    m = len(edges)
    adj = {x: set() for x in V}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    deg = {x: len(adj[x]) for x in V}
    d2 = sum(d*d for d in deg.values())
    d3 = sum(d**3 for d in deg.values())
    dad = sum(deg[u]*deg[v] for u, v in edges)
    tris = []
    V_list = sorted(V)
    for i in range(len(V_list)):
        a = V_list[i]
        for j in range(i+1, len(V_list)):
            b = V_list[j]
            if b not in adj[a]: continue
            for k in range(j+1, len(V_list)):
                c = V_list[k]
                if c in adj[a] and c in adj[b]:
                    tris.append((a, b, c))
    t3 = len(tris)
    tri_deg = sum(deg[a] + deg[b] + deg[c] for a, b, c in tris)
    # 2*c4 - d4 = sum_{uv not in E} binom(c(u,v), 2)
    c4_minus = sum(len(adj[u] & adj[v])*(len(adj[u] & adj[v]) - 1)//2
                   for u, v in combinations(V_list, 2) if (u, v) not in edges)
    phi1 = Q(d2, 4) - Q(t3)
    phi2 = -Q(m*m, 3) + Q(d3, 12) + Q(dad) - Q(c4_minus) - Q(tri_deg) - Q(d2, 2) + Q(m, 2) + Q(3*t3, 2)
    phi3_glob = -Q(m * d2) + Q(2 * m * t3) + Q(m * m, 3)
    return phi1, phi2, phi3_glob

def p_add(a, b): return tuple(x + y for x, y in zip(a, b))
def p_mul(a, b):
    N = len(a)
    res = [Q(0)] * N
    for i in range(N):
        if a[i] == 0: continue
        for j in range(N - i): res[i + j] += a[i] * b[j]
    return tuple(res)
def p_exp(a):
    N = len(a)
    res = [Q(0)] * N; res[0] = Q(1)
    term = [Q(0)] * N; term[0] = Q(1)
    for k in range(1, N):
        term = list(p_mul(tuple(term), a))
        inv = Q(1, k)
        term = [x * inv for x in term]
        res = [res[i] + term[i] for i in range(N)]
    return tuple(res)

def exact_delta_phi3_loc(V, edges, u, v):
    '''
    Compute exact RHS = - (order 1/n^3 residual of sum_{w in Z(u,v)} exp(Delta known_phi))
    which MUST equal Phi_3^loc(F + Delta_{uv,fresh}) - Phi_3^loc(F)!
    '''
    V_set = set(V) | {u, v}
    adj = {x: set() for x in V_set}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    assert v not in adj[u]
    forb = {u, v} | adj[u] | adj[v]
    p1_0, p2_0, p3g_0 = known_phi_parts(V_set, edges)
    
    total = (Q(0), Q(0), Q(0), Q(0))
    # Sum over w in V_set \ forb (multiplied by 1/n!)
    for w in V_set:
        if w not in forb:
            e_new = set(edges) | {tuple(sorted((u, v))), tuple(sorted((u, w))), tuple(sorted((v, w)))}
            p1, p2, p3g = known_phi_parts(V_set, e_new)
            s = p_exp((Q(0), p1 - p1_0, p2 - p2_0, p3g - p3g_0))
            # times 1/n:
            total = p_add(total, (Q(0), s[0], s[1], s[2]))
    # Fresh w: (n - |V_set|)/n * exp(...)
    w_fresh = max(V_set) + 1
    V_fresh = V_set | {w_fresh}
    e_fresh = set(edges) | {tuple(sorted((u, v))), tuple(sorted((u, w_fresh))), tuple(sorted((v, w_fresh)))}
    p1, p2, p3g = known_phi_parts(V_fresh, e_fresh)
    s_f = p_exp((Q(0), p1 - p1_0, p2 - p2_0, p3g - p3g_0))
    K = len(V_set)
    total = p_add(total, p_mul((Q(1), Q(-K), Q(0), Q(0)), s_f))
    assert total[0] == 1 and total[1] == 0 and total[2] == 0, f'Lower order failed: {total}'
    return -total[3], V_fresh, e_fresh

# Generate 100 diverse test cases (F, u, v) on 4..8 vertices!
rng = random.Random(20261230)
test_cases = []
# Add structured small graphs first (empty, edge, triangle, star, C4, K4-e, K4, Pasch, etc.)
structured = [
    (set([0,1]), set(), 0, 1),
    (set([0,1,2,3]), {(0,1),(1,2),(0,2)}, 0, 3),
    (set([0,1,2,3,4]), {(0,1),(1,2),(0,2),(0,3),(0,4),(3,4)}, 1, 3),
    (set([0,1,2,3,4]), {(0,1),(1,2),(2,3),(3,0)}, 0, 2),
    (set([0,1,2,3,4]), {(0,1),(1,2),(2,3),(3,4),(4,0)}, 0, 2),
    (set([0,1,2,3,4,5]), {(0,1),(1,2),(0,2),(0,3),(3,4),(0,4),(1,3),(3,5),(1,5),(2,4),(4,5),(2,5)}, 0, 5), # Pasch!
]
test_cases.extend(structured)

# Generate random connected/general graphs on 5..8 vertices
for trial in range(110):
    nv = rng.choice([5, 6, 7, 8])
    p_edge = rng.uniform(0.2, 0.75)
    V = set(range(nv))
    edges = set()
    for a, b in combinations(range(nv), 2):
        if rng.random() < p_edge:
            edges.add((a, b))
    non_edges = [e for e in combinations(range(nv), 2) if e not in edges]
    if not non_edges: continue
    u, v = rng.choice(non_edges)
    test_cases.append((V, edges, u, v))

A = []
b = []
for idx, (V, edges, u, v) in enumerate(test_cases):
    rhs, V_new, e_new = exact_delta_phi3_loc(V, edges, u, v)
    c0 = count_all_subgraphs(V, edges)
    c1 = count_all_subgraphs(V_new, e_new)
    row = [Q(x1 - x0) for x0, x1 in zip(c0, c1)]
    A.append(row)
    b.append(rhs)

print(f'Built {len(A)} exact equations over Q in {time.time()-t0:.2f}s. Solving...')

# Exact Gaussian elimination over Q
m_eq = len(A)
n_var = len(A[0])
M = [list(row) + [rhs] for row, rhs in zip(A, b)]
pivots = []
r = 0
for c in range(n_var):
    piv = None
    for i in range(r, m_eq):
        if M[i][c] != 0:
            piv = i; break
    if piv is None: continue
    M[r], M[piv] = M[piv], M[r]
    inv = Q(1) / M[r][c]
    M[r] = [x * inv for x in M[r]]
    for i in range(m_eq):
        if i != r and M[i][c] != 0:
            fac = M[i][c]
            M[i] = [M[i][j] - fac * M[r][j] for j in range(n_var + 1)]
    pivots.append(c)
    r += 1

inconsistent = [i for i in range(r, m_eq) if M[i][n_var] != 0]
print(f'RANK = {r} / {n_var}, INCONSISTENT ROWS = {len(inconsistent)} / {m_eq - r}')
if not inconsistent:
    sol = [Q(0)] * n_var
    for i, c in enumerate(pivots):
        sol[c] = M[i][n_var]
    print('\n=== EXACT O(1/n^3) CONNECTED SUBGRAPH COEFFICIENTS ===')
    for idx, ((vh, eh), coeff) in enumerate(zip(graph_list, sol)):
        if coeff != 0:
            print(f'  [{idx:2d}] v={vh}, e={len(eh):2d}, aut={conn_graphs[(vh,eh)]:3d}, edges={eh}  ==>  {coeff}')
    print(f'Total nonzero invariants: {sum(1 for x in sol if x != 0)} / {n_var}')
else:
    print('INCONSISTENT! Checking first failing residual:', M[inconsistent[0]][n_var])
