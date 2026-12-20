# Finite routing experiment

This file records the test performed by [ring.py](ring.py). It uses a marked slot and three available strips. The general proof in [Sections 3–5](../output/pdf/cubic.pdf) fixes the root layer in advance and uses two universal strips outside it. It prescribes all labels of each tuple. The two versions also differ by which way they cut the final damaged layer. For the formal argument see [RingCaps.lean](../Infinite/RingCaps.lean) and [RingFlex.lean](../Infinite/RingFlex.lean).

Let each layer have the cycle $L_i,R_i,L_{i+1},\ldots$ (indices modulo $m\ge 5$) and match each $L_i$ to an $R$ in the following layer. An incoming slot is an $R$, an outgoing slot an $L$. For a given set of incoming slots, omit from the cycle either the edges $R_iL_i$ at all selected slots or the edges $R_iL_{i+1}$ at all of them. These **uniform cuts** give a covering by disjoint paths from incoming to outgoing slots. The output index set is the input index set or its translate by 1. The bijection given by the paths can differ from the bijection of index sets.

Call a strip (consecutive run of layers) universal if it admits any prescribed initial and final slot sets of equal size $k=1,2,3$, with a specified input slot joined to a specified output slot. Its connecting matchings at either end can be included by relabelling. Assume three disjoint universal strips exist. Any longer run containing one is universal by using fixed uniform cuts elsewhere. Deleting any two layers leaves a run containing at least one whole universal strip.

## Two deleted vertices

For two holes in one layer, $R_i,L_j$, the residual layer consists of one or two paths with one endpoint of each colour. Close these in one cycle by the complementary strip. For distinct layers let $D$ denote the forward strip from the layer missing $R_i$ to the layer missing $L_j$, and $E$ the other strip. Either strip can be empty, meaning just an interlayer matching. The layers containing the holes are excluded from both strips.

**D universal.** On E use one slot and fixed uniform cuts, say all of the first kind. This gives a bijection from a starting $L_q$ to the finishing $R_p$. Choose $q$ outside $\{j-1,j\}$ with $p$ outside $\{i,i+1\}$. At most four choices are forbidden. In the layer missing $R_i$, cut $L_pR_p$ in the remaining path. The two paths join $L_{i+1}$ to $L_p$ and $R_p$ to $L_i$. In the layer missing $L_j$ cut $R_qL_q$. The two paths join $R_j$ to $L_q$ and $R_q$ to $R_{j-1}$. Route three paths through D on these prescribed sets, requiring that $L_i$ reach $R_q$ (either endpoint of the pair $R_q,R_{j-1}$ works). Together the paths form one cycle.

**E universal.** On D use four slots and fixed uniform cuts. Write $\sigma$ for the index bijection taking initial slot sets to final slot sets. It may differ from the path bijection. Take any set of four starting slots containing
$$\{i,i+1\}\cup\sigma^{-1}\{j-1,j\}.$$
In the layer missing $R_i$ denote the two extra selected $L$ slots by $L_p,L_q$ in path order from $L_{i+1}$ to $L_i$. Cutting $L_pR_p,L_qR_q$ gives a path between $L_{i+1},L_p$ and two paths from incoming to outgoing slots. Cutting $R_{p-1}L_p,R_{q-1}L_q$ gives a path between $L_q,L_i$ instead, again with two through paths. In the layer missing $L_j$, write $R_r,R_s$ for the two extra selected slots in path order from $R_j$ to $R_{j-1}$. Cut $R_rL_{r+1},R_sL_{s+1}$ to join $R_j,R_r$, leaving two through paths. Choose one of the first layer's two pairs whose image under D's actual path bijection is different from the latter pair. This prevents any closed component. What remains is two paths with four ends at E. If each path goes from one end of E to the other, prescribe the pairing through E that joins them in one cycle. If each path has both ends at the same end of E, either pairing works.

## An edge in layer zero

Put $x=R_0$, $y=L_0$. To find a spanning cycle using $xy$ and both other internal incident cycle edges, cut $R_2L_2$ and close by a one-path strip. For exactly one of those internal edges, cut the undesired one instead. For neither, cut both $L_0R_{-1}$ and $R_0L_1$ and use two paths through the complementary strip to close in a single cycle. Finally cut $xy$ and $R_2L_2$ and use two paths through the complementary strip to close the two remaining paths separately. Each of $x,y$ lies on its own circuit.

Thus the pole obtained by deleting $x,y$ has all four opposite-colour spanning paths and two disjoint paths covering the pole and joining the same-colour pairs. Deleting any remaining vertex $z$ leaves a spanning path joining the two ports of the other colour, by first deleting $z$ and whichever of $x,y$ has the opposite colour to $z$ and then removing the remaining root from the resulting cycle. The remaining root has degree two before its removal.

The proof needs only the routing hypothesis. The finite sanity test in `ring.py` checks it directly by propagation and explicitly assembles all the required spanning objects for one small ring.

## The other two pairings

In the punctured layer let $A=L_1$ and $B=R_{-1}$ be the ends of its remaining path. Let $C$ be the external neighbour of $L_0$ and $D$ the external neighbour of $R_0$. One through path in the complementary strip from $C$ to $D$ gives the pairing $AB,CD$. Cutting $R_2L_3$ in the remaining layer and using the two through paths from $C$ to the external neighbour of $R_2$ and from the external neighbour of $L_3$ to $D$ gives $AC,BD$. Together with the separated two-cycle cover these supply all three pairings.

## Finite check

Run `python3 ring.py` without optimization. The example has 96 layers, with 16 vertices per layer, and repeats a period of 24 permutations. The script checks 64, 3136 and 28224 marked transitions for one, two and three slots respectively. Each of the 1536 deletion tests fixes one root, and deletes one of 768 vertices of the opposite colour (the pair of roots is tested twice). The split is 16 same-layer, 752 short-strip and 768 long-strip tests. It also checks the four traversals of the root edge and the three pairings. Each check reconstructs the actual edge set and tests its degrees and connectivity. This check verifies the one example only.
