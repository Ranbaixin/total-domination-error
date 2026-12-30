# The largest error in Written on the Wall II, Problem 281

## 1. Statement and notation

Let $G$ be a finite simple connected graph of order $n\ge3$. A total dominating set $S$ gives **every** vertex a neighbor in $S$, including the vertices of $S$ themselves. Write $\gamma_t$ for its minimum size and $\mu$ for the size of a maximum matching. Put
$$
 \lambda(v)=\omega(G-N[v]),\qquad
 \ell=\min_v\lambda(v),\qquad f=|\{v:\lambda(v)=\ell\}|,
$$
where the empty graph has clique number zero. Thus $\lambda(v)$ is the independence number of the subgraph of $\overline G$ induced by the neighbors of $v$ in $\overline G$. Call a vertex with $\lambda(v)=\ell$ a minimizer. Use the signed integers
$$
 d=\gamma_t-\mu-f,\qquad D=n+3\mu-3\gamma_t.
$$
In [Problem 281](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=163), DeLaViña reports the conjectured inequality $d\le0$ for $n>2$. Counterexamples were reported previously. Here we compute the maximum signed error at each order. We will use the identity
$$
                     3d+D+3f=n.                              \tag{1}
$$

**Theorem.** For each $n\ge3$,
$$
 \max_{|V(G)|=n,\ G\ {\rm connected}} d(G)
 = \max\left\{0,\left\lfloor\frac{n-10}{3}\right\rfloor\right\}.
$$
In particular, a positive error is possible exactly from order thirteen onwards.

The upper bound follows from three estimates. A connected graph of order at least four has $D\ge1$. Two disjoint triangles with an edge between them give $D\ge6$. Two disjoint triangles with a common neighbor outside their union give $D\ge7$. The frequency argument in Section 6 guarantees one of the latter two configurations when $f=2$ and $\ell\ge2$. No estimate for a maximum packing of triangles is needed.

## 2. Local witnesses and removal of small components

For a vertex set $B$, take a set $S\subseteq B$ totally dominating $G[B]$ and a matching $E$ in $G[B]$. Their contribution is
$$
                  |B|+3|E|-3|S|.                            \tag{2}
$$
Contributions add on a partition by taking unions of the chosen sets and of the matchings. Edges between parts do not interfere. On all of $V(G)$ this gives a lower bound on $D$. The two witnesses may use the same vertices. Only the edges within the matching must be disjoint.

Equivalently, $D$ is additive over components without isolated vertices. If $F$ is any spanning subgraph of $G$ without isolated vertices, then
$$
 D(G)-D(F)=3\big(\mu(G)-\mu(F)\big)
             +3\big(\gamma_t(F)-\gamma_t(G)\big)\ge0.         \tag{3}
$$
Equality fixes both parameters separately at every intermediate graph.

Suppose every component of the graph currently under consideration has at least three vertices. Choose a set $W$ of roots. Delete $W$ temporarily and retain as a remainder all components of order at least three. The other components consist of $s$ isolated vertices and $t$ isolated edges. Each has at least one edge to $W$, since otherwise it was already a component before deletion. Call the $s$ vertices leaves relative to $W$. For each isolated edge choose an end incident with a root and call it the middle vertex, with the other end called the terminal vertex. These names refer to the chosen edges. An endpoint may have additional neighbors in $W$.

The piece $B$ formed by $W$ and these small components has $|B|=|W|+s+2t$. Suppose $S\subseteq W$ gives every root, leaf and middle vertex a neighbor in $S$. Suppose also that $E$ is a matching supported on the roots and leaves. Add all middle vertices to $S$ and all $t$ middle-terminal edges to $E$. The terminal vertices are now dominated, and the two increases cancel in (2). The resulting contribution is
$$
                |W|+s+2t+3|E|-3|S|.                         \tag{4}
$$
The remainder is disjoint from $B$ and can be treated independently.

### 2.1 Nonnegativity and strictness

**Lemma 1.** Every graph all of whose components have order at least three has $D\ge0$, with equality exactly when all components have order three.

**Proof.** Start with three vertices $a,b,c$ supporting the path $a-b-c$, allowing the edge $ac$. Such a triple exists in every nonempty graph under consideration. Indeed, every vertex in a component of order at least three lies on some two-edge path. Use this triple for $W$.

* If a leaf sees an endpoint, say $a$, select all three roots and match the leaf to $a$ as well as $b$ to $c$. Formula (4) gives $|B|-3\ge1$.
* Otherwise, if $t\ge2$, select all three roots and match $bc$. This gives $|B|-6\ge1$.
* In the remaining case every leaf sees $b$, and at most one middle vertex needs a root. Select $b$ and an endpoint $p$ so that any middle vertex sees one of the two. Such an endpoint exists because the middle vertex has a root neighbor. Match $bp$. This gives $|B|-3$.

Thus the piece contributes at least zero and contributes at least one if it has more than three vertices. Induction on the smaller remainder proves nonnegativity, starting with the empty remainder.

If $D=0$, this procedure partitions the graph into connected triples. No two triples can have an edge $uv$ between them. Indeed, in a connected triple, any prescribed vertex belongs to a two-vertex total dominating set. If $u$ sees both other vertices of its triple, select $u$ alone there and choose a two-vertex set containing $v$ in the other triple. With one matching edge in each triple, this has contribution $6+6-9=3$. The same argument applies if $v$ sees its two companions. In the only remaining case, the two vertices other than $u$ in its triple are adjacent, and likewise for $v$. Match these two pairs and add $uv$. Two selected vertices per triple suffice, giving $6+9-12=3$. Either improvement contradicts equality. Conversely each connected triple has $\gamma_t=2,\mu=1$ and $D=0$. $\square$

## 3. A direct edge between triangles

**Lemma 2.** If $G$ contains two vertex-disjoint triangles $X,Y$ and an edge $xy$ with $x\in X,y\in Y$, then $D(G)\ge6$.

**Proof.** Set $W=X\cup Y$ and split off the remainder as in Section 2. Lemma 1 applies to the remainder. We retain all available edges for constructing the witnesses on $B$. In particular $xy$ need not be a cut edge.

Let $L$ be the leaves and $M$ the middle vertices of the short components. Choose inclusion-minimal subsets $Q,R\subseteq W$ giving every member of $L,M$, respectively, a neighbor in the corresponding subset. Use the empty set for an empty target. Write
$$
 q=|Q|,\quad r=|R|,\quad P=Q\cup R,\quad p=|P|,\quad w=s+2t.
$$
Each member of a minimal covering set has a private neighbor in its target set, that is, a neighbor adjacent to no other member of the covering set. Otherwise the member could be deleted. These witnesses are distinct within each cover. Thus
$$
                w\ge q+2r,\qquad p\le q+r.                  \tag{5}
$$
A selected root set $S$ containing $P$ only needs to dominate the six roots. Put $h=|S|$. Given a matching of size $k$ on $W\cup L$, the required contribution in (4) is at least six precisely when
$$
                          w\ge3(h-k).                        \tag{6}
$$

**Choosing roots.** If all prescribed vertices of $P$ lie on one side, take that entire triangle and the endpoint of $xy$ on the opposite side. This also works for $P=\varnothing$. Otherwise select each prescribed vertex and complete the selection on each triangle to at least two vertices, adding no more than necessary. These sets totally dominate $W$, and
$$
 h\le6,\qquad h\ge5\ \Longrightarrow\ p\ge4,\qquad
 h=6\ \Longrightarrow\ p=6.                                  \tag{7}
$$
Indeed reaching five requires one full prescribed triangle and a prescription on the other, while six requires both full triangles.

**Case 1.** Suppose a four-edge matching exists on $W\cup L$. Use $k=4$. For $h\le4$ there is nothing to check. For $h=5$, (5)–(7) give $w\ge4\ge3$. For $h=6$ they give $w\ge6$. In all cases (6) holds.

**Case 2.** Suppose no four-edge matching exists on $W\cup L$. Use the three-edge matching consisting of $xy$ and the edges opposite $x,y$ in their triangles. The private leaves of $Q$ give two restrictions.

1. Two prescribed leaf-cover vertices in different triangles would give a four-edge matching, using their two private leaf edges and the two opposite triangle edges.
2. Two distinct leaf-cover vertices on the same side away from its endpoint of $xy$ would also give four edges. Use their private leaf edges, $xy$, and the opposite edge in the other triangle.

Consequently $q\le2$ and at most one member of $Q$ is outside $\{x,y\}$. These statements include $q=0,1$.

If $q+2r\le2$, take $S=\{x,y\}\cup Q\cup R$. This totally dominates $W$ because $x$ and $y$ dominate each other and their respective triangles. If $r=1$ then $q=0$. If $r=0$, at most one member of $Q$ needs to be added. Hence $h\le3$ and (6) holds.

If $q+2r\ge3$, use (7). For $h\le4$, we have $w\ge3$. For $h=5$ or $6$ use
$$
                     w\ge2(q+r)-q\ge2p-2 .
$$
The resulting bounds are $w\ge6$ and $w\ge10$, respectively. The corresponding requirements in (6) are six and nine. This exhausts the cases and proves the lemma. $\square$

The proof works for disjoint cliques of any orders at least three joined by an edge. Choose a triangle in each clique through the specified endpoint and apply the lemma to the resulting six roots. All remaining vertices, including any unused clique vertices, are treated by Section 2.

## 4. Two triangles with a common external neighbor

**Lemma 3.** Suppose $A,B$ are disjoint triangles, $z\notin A\cup B$, and $za,zb$ are edges for $a\in A,b\in B$. Then $D(G)\ge7$.

**Proof.** Use these seven vertices for $W$. Retain only the triangle edges and $za,zb$ on $W$, and retain just one attachment edge per small component, in addition to its internal edge if present. This gives a graph $J$ on the seven vertices with $s$ direct leaves and $t$ paths of length two attached. Lemma 1 and (3) reduce the claim to $D(J)\ge7$.

The following calculation also identifies the tight cases for the restricted graph $J$. Mark each root bearing a direct leaf by $L$, even if it also bears paths. Mark each remaining root bearing a path by $F$. Use $L,F$ also for the corresponding sets. Match one direct leaf at each $L$-root, all terminal edges of attached paths, and $m$ further edges in $W\setminus L$. Select $L\cup F$, all middle vertices, and $g$ additional roots. Each selected middle vertex dominates its terminal vertex and is itself dominated by the selected root. Each direct leaf also has a selected root neighbor. The middle vertices dominate all roots in $F$. It suffices to give every other root a selected neighbor in $W$. Formula (2) then gives
$$
 D(J)\ \ge\ 7+(s-|L|)+2(t-|F|)+C,\qquad
 C=3m+|L|-|F|-3g.                                             \tag{8}
$$

On each triangle write $v$ for its specified vertex, $p$ for the number of $F$-roots and $l$ for the number of $L$-roots. Match $m_T=\lfloor(3-l)/2\rfloor$ internal edges in $T\setminus L$. If two or more vertices are marked, or the sole mark is $F$, make no further selection. If the sole mark is $L$ away from $v$, add $v$. If the triangle is unmarked, add $v$ and request selection of $z$. If its only mark is $L$ at $v$, request $z$ without adding a vertex. With $g_T$ additions, the contribution before treating $z$ is $\delta_T=3m_T+l-p-3g_T$.

| $(p,l)$ | Extra condition | $g_T$ | $\delta_T$ | Requests $z$ |
|---|---|---:|---:|---|
| $(0,0)$ | | 1 | 0 | yes |
| $(1,0)$ | | 0 | 2 | no |
| $(0,1)$ | $v\in L$ | 0 | 4 | yes |
| $(0,1)$ | $v\notin L$ | 1 | 1 | no |
| $(2,0)$ | | 0 | 1 | no |
| $(1,1)$ | | 0 | 3 | no |
| $(0,2)$ | | 0 | 2 | no |
| $(3,0)$ | | 0 | 0 | no |
| $(2,1)$ | | 0 | 2 | no |
| $(1,2)$ | | 0 | 1 | no |
| $(0,3)$ | | 0 | 3 | no |

A zero row selects $v$. If $v$ is unselected, it already has a selected neighbor in its triangle and $\delta_T\ge1$, with equality only when just the other two vertices are marked $F$. In a zero row, or when $v$ is unselected and $\delta_T=1$, we can match the edge opposite $v$, leaving $v$ free. If also $z\notin L$, we can add the single matching edge $zv$, increasing $C$ by three. Write $\delta=\delta_A+\delta_B$.

* If $z\in F$, it is selected and dominated. The initial bound is $C\ge\delta-1$. When $\delta\le1$, a zero row allows the extra matching edge, so in every case $C>0$.
* If $z\in L$, it is selected. When either specified vertex is selected, $C\ge1+\delta$. Otherwise add one of the two specified vertices. Then $C\ge1+\delta-3\ge0$, with equality possible only when both unselected specified vertices have contributions one.
* Suppose $z$ is unmarked and requested. Select it. It has a selected neighbor on the requesting side. A request of contribution four gives $C\ge1$. Otherwise a requesting side is unmarked and an extra matching edge offsets the selection, giving $C\ge\delta$.
* Suppose $z$ is unmarked and not requested. Leave it unselected. If a specified vertex is selected, $C\ge\delta$, and at zero an extra edge makes the bound strict. If neither is selected, add one of them. Then $C\ge\delta-3$ with $\delta\ge2$. For $\delta\le3$ an unselected specified vertex of contribution one allows the extra edge. Again $C>0$.

This proves (8) with $C\ge0$. It also proves that $D(J)=7$ requires $s=|L|$, $t=|F|$, and one of the following rows, up to exchanging $A,B$.

| Case | Attachments | $\gamma_t(J)$ | $\mu(J)$ |
|---|---|---:|---:|
| I | None | 3 | 3 |
| II | A two-edge path at each vertex of $A$ | 8 | 6 |
| III | One leaf at $z$ and a two-edge path at each vertex of $(A\setminus\{a\})\cup(B\setminus\{b\})$ | 10 | 7 |

For I, take $z,a,b$ and match $za$ and the two opposite triangle edges. At least three selections are necessary, since with $z$ selected each triangle needs a vertex, and without $z$ each needs two. In II each attached path forces its middle vertex and either its root or its terminal vertex. The three disjoint requirements cost six. The remaining triangle together with $z$ costs at least two. Selecting only $z$ there leaves $B\setminus\{b\}$ undominated, and selecting only one vertex of $B$ there leaves that vertex without a selected neighbor. Take all three roots of $A$, their middle vertices, $z,b$. The matching in I with three terminal edges attains the order bound of six. In III the four path requirements cost eight. The direct leaf forces $z$ and a neighbor of $z$ is needed outside those four paths. Select the four roots, their middle vertices, $z,a$. Match the direct leaf, four terminal edges and an edge in each triangle. Removing $z$ leaves an isolated vertex and two seven-vertex components, proving the matching upper bound $1+3+3$. $\square$

## 5. Small local values

If $\ell=0$, a minimizer is universal. It and any neighbor totally dominate the graph. Since $\mu\ge1$ and $f\ge1$, we get $d\le0$.

If $\ell=1$, let $z$ be a minimizer. The set $U=V(G)\setminus N[z]$ is nonempty and independent. As there are no isolated vertices, each member of $U$ has a neighbor in $N(z)$. Choose an inclusion-minimal $Y\subseteq N(z)$ covering $U$ by open neighborhoods. Each $y\in Y$ has a private neighbor in $U$. These distinct neighbors give $\mu\ge|Y|$. The nonempty set $Y$ dominates $z$ and $U$, and $z$ dominates $N(z)$. Hence $\gamma_t\le1+|Y|$ and $d\le0$.

## 6. The frequency cases and the upper bound

Suppose $d>0$. Section 5 gives $\ell\ge2$. Since $\gamma_t\le n$, we have $1\le f<n$. Each nonminimizer $u$ has a clique of size greater than $\ell$ outside $N[u]$, so $n\ge4$. The following observation will be used with the **whole** clique before choosing any triangles.

> If $z$ is a minimizer and a clique $S$ of size greater than $\ell$ excludes $z$, then $z$ has a neighbor in $S$. Otherwise $S$ lies outside $N[z]$ and contradicts $\lambda(z)=\ell$.

**One minimizer.** Let $z$ be the unique minimizer and choose any neighbor $u$ of $z$. Since $u$ is a nonminimizer, take a clique $S$ of size greater than $\ell$ outside $N[u]$. It excludes $z$. The observation supplies $a\in S$ adjacent to $z$. Again $a$ is a nonminimizer, so take a clique $T$ of size greater than $\ell$ outside $N[a]$. The clique $S$ lies in $N[a]$, as does $z$, so $T$ avoids both. Apply the observation again to find $b\in T$ adjacent to $z$. Triangles in $S,T$ through $a,b$ and the vertex $z$ satisfy Lemma 3. Thus $D\ge7$.

**Two minimizers.** Choose a nonminimizer $u$ and a clique $S$ of size greater than $\ell$ outside $N[u]$. There are two exhaustive possibilities.

* If $S$ contains a minimizer $w$, choose a nonminimizer $a\in S$. This is possible even if both minimizers belong to $S$, since $|S|\ge3$. Choose a clique $T$ of size greater than $\ell$ outside $N[a]$. We have $S\subseteq N[a]$, hence $S\cap T=\varnothing$ and $w\notin T$. By the observation $w$ sees some $y\in T$. Take triangles through $w$ in $S$ and through $y$ in $T$. Lemma 2 applied to $wy$ gives $D\ge6$.
* If $S$ contains no minimizer, choose either minimizer $z$. It has a neighbor $a\in S$ by the observation. Now $a$ is a nonminimizer, and a clique $T$ of size greater than $\ell$ outside $N[a]$ avoids $S$ and $z$. The observation gives a neighbor $b$ of $z$ in $T$. The two triangles through $a,b$ and the external vertex $z$ give $D\ge7$ by Lemma 3.

In particular, **$f=2$ and $\ell\ge2$ imply $D\ge6$** for every connected graph of order at least three, independently of the sign of $d$. The argument uses $n>2$ to choose $u$. It does not assume that arbitrary disjoint triangles are connected by a single edge. In the first case the guaranteed cross edge starts at the minimizer $w$, whereas $a$ has no neighbors in $T$.

**At least three minimizers.** Lemma 1 gives $D\ge1$ because $G$ is connected and $n\ge4$.

Together these estimates yield
$$
 D+3f\ \ge\
 \begin{cases}
 7+3=10,& f=1,\\
 6+6=12,& f=2,\\
 1+3f\ge10,& f\ge3.
 \end{cases}
$$
By (1), $3d\le n-10$ for every positive error. For nonpositive error the theorem's upper bound is immediate. This proves the upper bound at every order.

## 7. Attainment

For $3\le n\le12$ a star has $\gamma_t=2$, $\mu=1$, $\ell=0$ and $f=1$. For $n\ge13$ write $n=7+3q+t$, with $q\ge2$ and $0\le t\le2$. Begin with the seven vertices and eight edges of Lemma 3. Add $q$ paths $z-x_i-y_i-w_i$ that meet pairwise exactly at $z$, and attach $t$ leaves directly to $z$. All new vertices are distinct. The graph outside $N[z]$ is $(q+2)K_2$, with one edge from each triangle and the $q$ edges $y_iw_i$. Every other vertex has a whole triangle outside its closed neighborhood. Thus $\ell=2$ and $f=1$.

Removing $z$ leaves two triangles, $q$ three-vertex paths and $t$ isolated vertices. Hence $\mu\le q+3$, attained by the matching of case I and the $q$ edges $y_iw_i$. Each $w_i$ forces $y_i$ and then either $x_i$ or $w_i$ must be selected. These $q$ disjoint requirements cost $2q$. With $z$ selected each triangle still needs a selection, and without $z$ each needs two. Thus at least three of the seven original vertices are necessary. Selecting $z,a,b$ and all $x_i,y_i$ suffices. This proves $\gamma_t=2q+3$ and $d=q-1=\lfloor(n-10)/3\rfloor$. $\square$

## 8. Scope and precedents

A [public account from 30 July 2026](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-graffiti-conj281-total-domination-2corona-bridge.html) attributes a family of counterexamples to Opus 5 in AI Village. Here is a direct check. Join two copies of $K_p$ by one edge for $p\ge3$. Attach a path $a-x_a-y_a$ at each original vertex $a$, using two new vertices per path. Every leaf forces its middle vertex, which needs either endpoint. Taking all original and middle vertices attains $\gamma_t=4p$. The original graph has a perfect matching, using the bridge for odd $p$. With all terminal edges this gives $\mu=3p$. Deleting the closed neighborhood of a bridge endpoint leaves a clique of size $p-1$ and no larger clique. For every other vertex a whole original clique survives. Thus $f=2$ and $d=p-2$ at order $6p$. The maximum at that order is $2p-4$ by the theorem. At order 18 the respective errors are one and two.

An earlier construction appears after Theorem 5 in [Henning and Yeo, Discrete Mathematics 313 (2013), 174–181](https://www.sciencedirect.com/science/article/pii/S0012365X12004372). The same end of a four-vertex path has one neighbor in each of several disjoint triangles. With two triangles it coincides with the ten-vertex instance $q=1,t=0$ of the construction described in Section 7. Our proof varies the number of paths at the center and adds up to two leaves there.

The [Lean statement proposed for the original conjecture](https://github.com/google-deepmind/formal-conjectures/blob/64b09e50112a7c55cedb7cd6ff02d7353c67ecf2/FormalConjectures/WrittenOnTheWallII/GraphConjecture281.lean#L39-L45) concerns the inequality before taking the maximum. The development here defines the graph parameters independently. No priority claim is made for the counterexamples, the construction, or the sharp bound.

## 9. Formal targets

The three [comparison targets](Challenge.lean) require existence and uniqueness of the four parameters, attainment and a universal upper bound on the signed error, and the exact set of orders admitting a violation. The proof combines [small local values](WOW281Small.lean), [seven-vertex analysis](WOW281Core.lean), [the reduction](WOW281Reduction.lean) and [the case of a direct edge](WOW281Twin.lean). The last module gives $D\ge6$ in that case. The final reduction needs only $D\ge4$ when $f=2$. The [construction](WOW281Attain.lean) and [parameter lemmas](WOW281Parameters.lean) complete [the three theorems](Solution.lean). The comparison makes no separate claim about the classification of all maximizing graphs.
