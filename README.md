# Alon’s lower bound for arc-disjoint cycles from minimum outdegree

## Original statement

Let $k\ge 0$ be an integer. Every finite nonempty digraph without parallel arcs and with minimum outdegree at least $k$ contains a family of $r$ pairwise arc-disjoint directed cycles with $128r\ge k^2$.

## Source or original work

Noga Alon established this bound in Disjoint Directed Cycles, improving on an earlier result for regular digraphs by Alon, McDiarmid and Molloy. The cycle and arc set definitions adapt those of @LAPRAI in Open Math Agents to allow loops.

## Definitions and assumptions

As in Alon's paper, loops are permitted. Each loop contributes one to the outdegree and is a cycle of length one. Opposite arcs are distinct. A cycle has no repeated vertex before its return. Distinct cycles may share vertices.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Arc-disjoint directed cycles in regular directed graphs

https://www.openproblemgarden.org/op/arc_disjoint_directed_cycles_in_regular_directed_graphs

Paper 6b280ae6cd5ecce90f91e3ad / 6 / root

SHA-256: 219a8e5aa7e2064095550d0e7fe55e09ea43623469356eb7865b3b8c106405c4

Open Problem Garden 49573, discussion, second paragraph, final sentence citing Alon

It was then improved by Alon [A] who showed that every directed graph with minimum outdegree at least $ k $ contains at least $ \frac{1}{128}k^2 $ arc-disjoint directed cycles.
