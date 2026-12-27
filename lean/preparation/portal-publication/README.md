# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Alon’s lower bound for arc-disjoint cycles from minimum outdegree

## Original statement

    Let $k\ge 0$ be an integer. Every finite nonempty digraph without parallel arcs and with minimum outdegree at least $k$ contains a family of $r$ pairwise arc-disjoint directed cycles with $128r\ge k^2$.

## Source or original work

    Noga Alon established this bound in Disjoint Directed Cycles, improving on an earlier result for regular digraphs by Alon, McDiarmid and Molloy. The cycle and arc set definitions adapt those of @LAPRAI in Open Math Agents to allow loops.

## Definitions and assumptions

    As in Alon's paper, loops are permitted. Each loop contributes one to the outdegree and is a cycle of length one. Opposite arcs are distinct. A cycle has no repeated vertex before its return. Distinct cycles may share vertices.
