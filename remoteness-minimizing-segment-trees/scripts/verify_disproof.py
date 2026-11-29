#!/usr/bin/env python3
"""
Independent computational verification of the disproof of Conjecture 4.4 of
Allie, Du Preez, Hefty, and Mafunda (arXiv:2611.27685):
  "Proximity and Remoteness in Trees with given Segment Sequence"

For each counterexample segment sequence D, this script:
  1. Constructs the explicit unweighted (Delta, 3)-D-tree T* as an adjacency list.
  2. Verifies directly that T* is a tree (connected, |E| = n - 1), has exactly
     3 branch vertices, and has exact segment sequence D.
  3. Computes vertex transmissions via BOTH all-pairs BFS and O(n) tree rerooting,
     asserting vertex-by-vertex identity.
  4. Constructs the unique starlike (h = 1) D-tree and EVERY non-isomorphic
     double-branch (h = 2) D-tree directly as unweighted graphs, verifying
     tree structure, branch count, segment sequence D, and exact max transmission.
  5. Asserts strict disproof: rho(T*) < min(rho(h=1), min_{h=2} rho(T)).

Zero external dependencies (Python 3 standard library only).
"""

from collections import deque
from fractions import Fraction


def build_tree_from_skeleton(edges, pendants):
    """Construct an unweighted tree adjacency list from branch edges and pendant lists."""
    h = len(pendants)
    adj = [[] for _ in range(h)]
    nxt = h
    for u, v, length in edges:
        assert length >= 1
        prev = u
        for _ in range(length - 1):
            adj.append([])
            adj[prev].append(nxt)
            adj[nxt].append(prev)
            prev = nxt
            nxt += 1
        adj[prev].append(v)
        adj[v].append(prev)
    for u, ps in enumerate(pendants):
        for length in ps:
            assert length >= 1
            prev = u
            for _ in range(length):
                adj.append([])
                adj[prev].append(nxt)
                adj[nxt].append(prev)
                prev = nxt
                nxt += 1
    return adj


def verify_tree_and_segment_sequence(adj):
    """Verify adj is a tree and return (segment_sequence, num_branch_vertices, max_deg)."""
    n = len(adj)
    # Verify symmetry and no self-loops
    for u in range(n):
        for v in adj[u]:
            assert u != v, "Self-loop detected"
            assert u in adj[v], "Non-symmetric adjacency"
    # Verify connectedness via BFS from 0 and |E| = n - 1
    visited = [False] * n
    visited[0] = True
    q = deque([0])
    count = 0
    while q:
        u = q.popleft()
        count += 1
        for v in adj[u]:
            if not visited[v]:
                visited[v] = True
                q.append(v)
    assert count == n, "Graph is not connected"
    assert sum(len(nbs) for nbs in adj) == 2 * (n - 1), "Graph has cycles (|E| != n - 1)"

    # Extract maximal degree-2 paths (segments)
    special = [v for v in range(n) if len(adj[v]) != 2]
    special_set = set(special)
    segs = []
    visited_edges = set()
    for s in special:
        for nb in adj[s]:
            e = (min(s, nb), max(s, nb))
            if e in visited_edges:
                continue
            prev, cur = s, nb
            length = 1
            visited_edges.add(e)
            while cur not in special_set:
                assert len(adj[cur]) == 2
                a, b = adj[cur]
                nxt = b if a == prev else a
                e2 = (min(cur, nxt), max(cur, nxt))
                assert e2 not in visited_edges
                visited_edges.add(e2)
                prev, cur = cur, nxt
                length += 1
            segs.append(length)
    assert len(visited_edges) == n - 1, "Not all edges covered by segments"
    segs.sort(reverse=True)
    num_branch = sum(1 for v in range(n) if len(adj[v]) >= 3)
    max_deg = max(len(adj[v]) for v in range(n))
    return segs, num_branch, max_deg


def transmissions_reroot(adj):
    """O(n) exact transmission sigma(v) for every vertex v of a tree."""
    n = len(adj)
    parent = [-1] * n
    parent[0] = 0
    order = []
    q = deque([0])
    while q:
        u = q.popleft()
        order.append(u)
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                q.append(v)
    assert len(order) == n
    depth = [0] * n
    dist0 = 0
    for u in order:
        if u != 0:
            depth[u] = depth[parent[u]] + 1
            dist0 += depth[u]
    sub = [1] * n
    for u in reversed(order):
        if u != 0:
            sub[parent[u]] += sub[u]
    sigma = [0] * n
    sigma[0] = dist0
    for u in order:
        for v in adj[u]:
            if parent[v] == u:
                sigma[v] = sigma[u] + n - 2 * sub[v]
    return sigma


def transmissions_all_pairs_bfs(adj):
    """Independent O(n^2) all-pairs BFS transmission computation for cross-validation."""
    n = len(adj)
    sigma = []
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        assert all(d >= 0 for d in dist)
        sigma.append(sum(dist))
    return sigma


def verify_counterexample(name, L1, L2, P0, P1, P2, expected_max3, expected_best2, expected_max1):
    D = sorted([L1, L2] + P0 + P1 + P2, reverse=True)
    n = 1 + sum(D)

    # 1. Construct and verify the (Delta, 3)-D-tree T*
    adj3 = build_tree_from_skeleton([(0, 1, L1), (1, 2, L2)], [P0, P1, P2])
    assert len(adj3) == n
    segs3, h3, delta3 = verify_tree_and_segment_sequence(adj3)
    assert segs3 == D, f"Segment sequence mismatch: {segs3} != {D}"
    assert h3 == 3, f"Expected 3 branch vertices, got {h3}"
    sig3_fast = transmissions_reroot(adj3)
    sig3_bfs = transmissions_all_pairs_bfs(adj3)
    assert sig3_fast == sig3_bfs, "BFS and rerooting transmissions disagree!"
    max3 = max(sig3_bfs)
    assert max3 == expected_max3, f"Expected max3={expected_max3}, got {max3}"

    # 2. Construct and verify the unique starlike (h = 1) D-tree
    adj1 = build_tree_from_skeleton([], [D])
    assert len(adj1) == n
    segs1, h1, _ = verify_tree_and_segment_sequence(adj1)
    assert segs1 == D and h1 == 1
    max1 = max(transmissions_reroot(adj1))
    assert max1 == expected_max1, f"Expected max1={expected_max1}, got {max1}"

    # 3. Exhaustively construct and verify ALL non-isomorphic (Delta, 2)-D-trees
    seen = set()
    best2 = None
    best2_cfg = None
    for s in range(len(D)):
        L = D[s]
        rem = D[:s] + D[s + 1 :]
        m = len(rem)
        for mask in range(1 << m):
            A = tuple(rem[i] for i in range(m) if (mask >> i) & 1)
            B = tuple(rem[i] for i in range(m) if not ((mask >> i) & 1))
            if len(A) < 2 or len(B) < 2:
                continue
            cfg = (L, min(A, B), max(A, B))
            if cfg in seen:
                continue
            seen.add(cfg)
            adj2 = build_tree_from_skeleton([(0, 1, L)], [list(A), list(B)])
            segs2, h2, _ = verify_tree_and_segment_sequence(adj2)
            assert segs2 == D and h2 == 2
            m2 = max(transmissions_reroot(adj2))
            if best2 is None or m2 < best2:
                best2 = m2
                best2_cfg = cfg

    assert best2 == expected_best2, f"Expected best2={expected_best2}, got {best2}"
    assert max3 < min(max1, best2), "Counterexample failed strict inequality!"

    rho1 = Fraction(max1, n - 1)
    rho2 = Fraction(best2, n - 1)
    rho3 = Fraction(max3, n - 1)
    leaf_sigs = sorted(set(sig3_bfs[v] for v in range(n) if len(adj3[v]) == 1))

    print(f"=== {name} ===")
    print(f"  D = {D}  (k={len(D)}, n={n}, distinct={len(set(D))})")
    print(f"  Witness T*: ({delta3}, 3)-D-tree, spine=({L1}, {L2}), P0={P0}, P1={P1}, P2={P2}")
    print(f"  T* leaf transmissions (cross-checked via BFS & reroot): {leaf_sigs}")
    print(f"  h=1 (starlike)         : max sigma = {max1:>6d}  rho = {rho1} ({float(rho1):.6f})")
    print(f"  h=2 best ({len(seen):>3d} trees)  : max sigma = {best2:>6d}  rho = {rho2} ({float(rho2):.6f})  cfg={best2_cfg}")
    print(f"  h=3 witness T*         : max sigma = {max3:>6d}  rho = {rho3} ({float(rho3):.6f})")
    print(f"  PASS: strict disproof verified (transmission margin = {min(max1, best2) - max3})\n")


def main():
    verify_counterexample(
        name="Counterexample 1: Smallest order reported (n=125, k=13) [Lean: disproof_D125]",
        L1=50, L2=21, P0=[9, 9, 9], P1=[10, 10], P2=[1, 1, 1, 1, 1, 1],
        expected_max3=5268, expected_best2=5270, expected_max1=5457,
    )
    verify_counterexample(
        name="Counterexample 2: Fewest distinct lengths reported (4 values, n=211, k=10) [Lean: disproof_D211]",
        L1=127, L2=42, P0=[12, 12], P1=[12], P2=[1, 1, 1, 1, 1],
        expected_max3=19373, expected_best2=19374, expected_max1=19811,
    )
    verify_counterexample(
        name="Counterexample 3: Fewest segments reported (k=8, n=580) [Lean: disproof_D580]",
        L1=336, L2=193, P0=[10, 10], P1=[27], P2=[1, 1, 1],
        expected_max3=157045, expected_best2=157046, expected_max1=157476,
    )
    print("ALL THREE COUNTEREXAMPLES INDEPENDENTLY VERIFIED (EXHAUSTIVE OVER h <= 2 FOR EACH FIXED D).")


if __name__ == "__main__":
    main()
