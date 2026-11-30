# Homotopy Cardinality of Dependent Sums in All Dimensions: A Representative-Free Formalization in Cubical Agda

Nikodem Witkowski, Independent Scholar, ORCID [0009-0008-8241-7059](https://orcid.org/0009-0008-8241-7059)

## Abstract

Homotopy cardinality counts a π-finite space together with its symmetries: each component contributes the alternating product of the orders of its homotopy groups. I give a constructive proof, formalized in Cubical Agda for every truncation level, of the dependent-sum formula for this invariant. Let \(B\) be a π-finite \(n\)-type and \(P\) a family of π-finite \((n-1)\)-types over \(B\) in the same universe. Then \(\sum_{b:B}P(b)\) is a π-finite \(n\)-type, and its cardinality is the sum over the components of \(B\) of fiber cardinality times component weight. The weight of a component is the reciprocal of the cardinality of its loop space. Bases need not be connected, and bases and fibers may be empty. Because the invariant is stable under raising the truncation bound, the same formula holds for bases and fibers of arbitrary bounded levels, and I formalize this corollary as well. The numerical identity is classical. What is new is a constructive derivation for an invariant defined intrinsically, by recursion from finite-set cardinality, finite sums and certified inversion of positive rationals. The proof chooses no points in components, no orbit representatives and no fraction representatives. Its induction has to pass through the general case, since loop spaces are rarely connected, and I eliminate mere existence only into propositions that bundle a finiteness witness with an equation. Examples combine nontrivial monodromy with nontrivial first and second homotopy.

## 1. Introduction

Homotopy cardinality counts objects with symmetry. A finite groupoid contributes \(1/|\mathrm{Aut}(x)|\) for each isomorphism class of objects \(x\), and a connected π-finite 2-type contributes \(|\pi_2|/|\pi_1|\). In general a component of a π-finite space contributes \(\prod_i|\pi_i|^{(-1)^i}\), so that reciprocals and ordinary factors alternate with the dimension [6, 7]. The invariant earns its place through one rule of computation, a Fubini formula for families. The cardinality of a total space is the sum, over the components of the base, of the cardinality of the fiber times the weight of the component. Gálvez-Carrillo, Kock and Tonks prove this rule for finite ∞-groupoids [7, Lemma 3.5], and in classical homotopy theory the argument takes a few lines.

In univalent foundations the same statement is considerably harder to reach, and I find the reasons instructive. The first is definitional. Cardinality has to be a function out of the type, so it cannot depend on a chosen point in each component, on a chosen representative of each orbit of a monodromy action, or on a chosen numerator and denominator for each rational number. None of these choices is available as a function out of a truncation. The second reason is structural. The natural proof inducts on the truncation level and reduces the loop spaces of the total space to families over the loop spaces of the base. Those loop spaces are rarely connected, since their components are the elements of the fundamental group, so the induction cannot be run on connected bases alone. It must carry the statement for arbitrary bases at every level.

I prove the formula in this setting for every truncation level and formalize the proof in Cubical Agda [15]. I write \(\mathcal U\) for a universe, \(\pi_0X\) for the set truncation of \(X\), and \(\Omega_xX\) for the loop space \(x=x\).

**Theorem 1 (dependent sums).** Let \(n\geq1\). Let \(B:\mathcal U\) be a π-finite \(n\)-type and \(P:B\to\mathcal U\) a family of π-finite \((n-1)\)-types. Then \(E:\equiv\sum_{b:B}P(b)\) is a π-finite \(n\)-type and

\[
\operatorname{hcard}_n(E)
 =\sum_{c\in\pi_0B}F(c)\,w_B(c),
\tag{1}
\]

where \(F,w_B:\pi_0B\to\mathbb Q\) are the functions determined by \(F([b])=\operatorname{hcard}_{n-1}(P(b))\) and \(w_B([b])=1/\operatorname{hcard}_{n-1}(\Omega_bB)\). No pointedness, connectedness or inhabitation is assumed of \(B\) or of any fiber.

The functions \(F\) and \(w_B\) are obtained by descent along the set truncation, so the right-hand side of (1) never mentions a point of a component. An empty base gives the empty sum, and an empty fiber contributes zero.

**Remark 2 (homotopy-group form).** Iterating loop translation gives the familiar expression

\[
w_B([b])=\prod_{i=1}^{n}|\pi_i(B,b)|^{(-1)^i}.
\tag{2}
\]

This identification is standard mathematics, and I use it only as a reading of the recursive weight. I have not formalized it for general \(n\); the formalization compares the recursive invariant with independently defined homotopy-group expressions in dimensions one and two (Proposition 7).

The adjacent levels in Theorem 1 are the natural shape for the induction, though they are narrower than the classical statement. The invariant is unchanged when the truncation bound is raised (Proposition 6), and the component weights are unchanged as well, so both base and fibers can be lifted to a common level before Theorem 1 is applied.

**Corollary 3 (bounded levels).** Let \(m\geq1\) and \(k\geq0\), let \(B:\mathcal U\) be a π-finite \(m\)-type and \(P:B\to\mathcal U\) a family of π-finite \(k\)-types. Then \(E=\sum_{b:B}P(b)\) is a π-finite \(\max(m,k+1)\)-type and \(\operatorname{hcard}(E)=\sum_{c\in\pi_0B}F(c)\,w_B(c)\), where \(F([b])=\operatorname{hcard}_k(P(b))\) and \(w_B([b])=1/\operatorname{hcard}_{m-1}(\Omega_bB)\) are computed at the original levels of fiber and base.

By Proposition 6 the cardinality of \(E\) does not depend on the level at which it is computed, which is why I write it without a subscript. The case \(k=m\) covers families whose fibers sit at the same level as the base, as fibers of maps between \(m\)-types typically do.

A small example shows what the weights do. Over the discrete base \(\mathsf{Bool}\) with fibers \(\mathsf{Unit}\) and \(\mathsf{Bool}\), both components have weight one, and (1) gives \(1+2=3\), the number of points of the total space. Multiplying a single fiber by the cardinality of the base, as one may for connected bases, would give 2 or 4 depending on which fiber was chosen. Over the connected base \(\mathsf{BAut}(\mathsf{Fin}\,2)\), whose loop space has two points, the tautological family of two-element sets gives \(2\cdot\tfrac12=1\), and the total space, the type of pointed two-element sets, is indeed contractible. Both computations are checked in the artifact (§10).

### Prior work

Baez and Dolan describe the alternating-product invariant and its multiplicativity over connected bases [6]. Gálvez-Carrillo, Kock and Tonks develop homotopy cardinality for finite ∞-groupoids and prove the fiberwise formula \(|E|=\sum_{[b]\in\pi_0B}|E_b|\,|B_{[b]}|\). In their journal version, Lemma 3.4 gives connected multiplicativity, Lemma 3.5 the fiberwise formula, and Lemma 3.10 the identification of component weight with reciprocal loop cardinality [7]. I make no claim of numerical priority for (1). For π-finite types in a single universe, Corollary 3 has the generality of their fiberwise formula, and my contribution lies in how I derive it.

Ortiz-Muñoz [1, Thm. 3.4], crediting Omer Cantor, proves a dependent-sum formula over a 1-truncated base. The theorem assumes that the fibers have bounded truncation level and decidable equality, and its proof chooses a set \(Y_x\subseteq P_x\) of orbit representatives. Two observations locate my contribution relative to that result. The stabilizer count in its proof only needs to decide equality of transported fiber *components*. I derive this decision from the finiteness of component sets instead of assuming it, and I replace the chosen representatives by elimination into propositions and sets. As stated, decidable equality of the fiber type already makes each fiber a set by Hedberg's theorem [5], so in that formulation the fibers are 0-types, whereas mine may be π-finite types of any bounded level. For π-finite types, Theorem 1 and Corollary 3 therefore treat the higher-base question raised in [1, Remark 3.5 and Discussion].

Closure of π-finite types under dependent sums has direct antecedents. The agda-unimath library proves it for truncated π-finite types at separate universe levels, and Anel establishes closure properties of π-finite spaces in general [2, 3]. agda-unimath also formalizes finite-set cardinality and dependent-sum counting. In the snapshot I inspected I did not locate a rational-valued homotopy or groupoid cardinality, or a dependent-sum formula for such an invariant; the species documentation mentions groupoid cardinality informally. This comparison is tied to that snapshot and supports no claim to a first formalization. The numerical layer of my development builds on the finite-cardinality and finite-choice infrastructure of the Cubical library [4].

### Contributions

1. A constructive proof of Theorem 1 for every \(n\geq1\), closed by natural-number recursion, for an intrinsically defined rational invariant, together with the bounded-level Corollary 3 (§§3–8).
2. A representative-free method. I package finiteness and the cardinality equation as a single proposition before eliminating mere existence (§7.1). I define rational inversion through certified inverse packets (§3.2), and I separate coherent descent from finite counting by a raw transport quotient (§6.1).
3. Reusable results: hom-space finiteness without decidable identity (Lemma 4), a component–orbit equivalence for pointed connected bases with no truncation hypothesis (Lemma 8), finite-indexed additivity (Lemma 10), and stability under raising the truncation bound (Proposition 6).
4. Witness-independent agreement with independently defined groupoid and 2-type cardinalities, and examples combining nontrivial monodromy with nontrivial \(\pi_1\) and \(\pi_2\) (§§3.5, 10).

### Context

Finite gauge theory supplies natural π-finite spaces. For a finite group \(G\) and a closed surface \(\Sigma\), the groupoid cardinality of \(\operatorname{Map}(\Sigma,BG)\) is the partition function of untwisted two-dimensional Dijkgraaf–Witten theory [8, 11]. For a finite 2-group \(\mathcal G\) the analogous mapping space \(\operatorname{Map}(\Sigma,B\mathcal G)\) is a π-finite 2-type whose mass \(\sum_{[f]}|\pi_2(X,f)|/|\pi_1(X,f)|\) is an instance of Quinn's finite-total-homotopy construction [10], as reconstructed by Faria Martins and Porter [9, 11]. Dependent-sum formulas are the numerical shadow of integrating along maps between such field spaces, and restriction maps of this kind usually have fibers at the same level as their base, which is the case Corollary 3 covers. I formalize none of the gauge-theoretic structure: there are no field spaces, restriction maps or gluing operators in the artifact. Sati and Schreiber develop the quantization of higher gauge fields through linear ∞-local systems [12, 13]. The invariant I study is a single rational number attached to a π-finite type, a much coarser object than their linear constructions.

## 2. Conventions and recursive finiteness

### 2.1. Conventions

I work in univalent foundations with function extensionality, propositional and set truncations and the higher inductive types of Cubical Agda [14, 15]. In the prose I follow the HoTT book's convention for \(n\)-types, in which an \(n\)-type has Agda h-level \(n+2\). The subscript in the Agda notation `ST.∥ X ∥₂` for \(\pi_0X\) is therefore an h-level index and not a homotopy dimension. Three numberings meet in the formal development, and I fix them once in the following table.

| Mathematics | Base | Fibers | Agda statement |
|---|---|---|---|
| Theorem 1 at level \(n\geq1\) | π-finite \(n\)-type, `PF n` | π-finite \((n-1)\)-types, `PF (n-1)` | `FubiniStatement ℓ (n-1)` |
| Corollary 3 | π-finite \(m\)-type, `PF (suc m')` with \(m=m'+1\) | π-finite \(k\)-types, `PF k` | `bounded-dependent-sum-formula` |

I write \(T(n)\) for Theorem 1 at level \(n\), so that the code's stage \(k\) is \(T(k+1)\).

### 2.2. π-finiteness as geometric data

I define the predicate `PF n X` by recursion on \(n\). At level zero it is finite-set structure. At a successor it supplies the truncation bound, finiteness of the set of components, and recursively finite loop spaces at every point:

```agda
PF : (n : ℕ) (X : Type ℓ) → Type ℓ
PF zero X = isFinSet X
PF (suc n) X = isOfHLevel (suc (suc (suc n))) X ×
  (isFinSet ST.∥ X ∥₂ × ((x : X) → PF n (x ≡ x)))
```

Every `PF n X` is a proposition, since it is built from products and dependent products of propositions. Its fields contain geometric finite data and no numerical equation, so the cardinality laws proved later are consequences of the definition and are nowhere assumed. Equivalences transfer `PF` recursively. An equivalence \(X\simeq Y\) moves the truncation bound, induces an equivalence of component sets, and induces equivalences of loop spaces at corresponding points. None of this requires transporting a cardinality formula along a path of types.

Finiteness of components supplies exactly the decision that hom-spaces need, which is the first place where a choice is avoided.

**Lemma 4 (hom-space finiteness, `PF-hom`).** If `PF (suc n) X` and \(x,y:X\), then `PF n (x ≡ y)`.

*Proof.* I decide \([x]=[y]\) in the finite set \(\pi_0X\). In the negative case the hom-space is empty and hence π-finite. In the positive case the decision supplies only a mere path \(\|x=y\|\). An actual path \(p\) would give the equivalence \((x=x)\simeq(x=y)\) of concatenation with \(p\). Since the target `PF n (x ≡ y)` is a proposition, truncation elimination produces it from the mere path. ∎

The proof chooses no path and never assumes decidable identity of \(X\). I use the same lemma later to make each lift type in the connected step π-finite (§5.1).

## 3. The intrinsic invariant

### 3.1. Finite rational sums

A finite-set structure on \(A\) provides a natural number \(r\) and the mere existence of an equivalence \(A\simeq\mathsf{Fin}\,r\). I first evaluate a sum \(\sum_{a:A}f(a)\) in \(\mathbb Q\) along an explicit enumeration. Invariance of the evaluation under reindexing makes it weakly constant in the enumeration. A weakly constant map into a set factors through the propositional truncation [16], which in Agda is the eliminator `PT.rec→Set`. The resulting sum satisfies extensionality, reindexing along equivalences, and reindexing along finite dependent sums. In the formalization the sum `qsum` sits behind an `abstract` boundary, and I export these laws as propositional equations (§9).

### 3.2. Certified positive inversion

The recursive definition must invert loop cardinalities without choosing a fraction representative for each rational. For \(q:\mathbb Q\), I let `Positive q` be the propositional truncation of a representation \(q=a/d\) with \(a>0\) and \(d\) a positive natural number. The elimination targets a certified inverse packet,

\[
\operatorname{CertifiedInverse}(q)
 =\sum_{r:\mathbb Q}(qr=1)\times\operatorname{Positive}(r).
\tag{3}
\]

Any two right inverses of \(q\) agree by commutative-monoid algebra, and equality in \(\mathbb Q\) and positivity are propositions, so the packet (3) is a proposition. An explicit positive fraction has an explicit positive inverse. I define the function `reciprocal` by eliminating a mere positive representation of \(q\) into (3) and projecting the rational field.

**Lemma 5 (certified reciprocal).** For each positive \(q\), `reciprocal` satisfies the inverse law, is positive, does not depend on the positivity witness, and respects equality of its arguments. No rational inverse axiom and no choice of fraction is used.

### 3.3. Definition and positivity

For π-finiteness witnesses \(f\), I define the invariant by

\[
\begin{aligned}
\operatorname{hcard}_0(X;f)&=|X|\quad\text{in }\mathbb Q,\\
\operatorname{wt}_{n+1,X}(x;f)
 &=\frac{1}{\operatorname{hcard}_n(\Omega_xX;f_x)},\\
\operatorname{hcard}_{n+1}(X;f)
 &=\sum_{c\in\pi_0X}\operatorname{wt}_{n+1,X}(c;f),
\end{aligned}
\tag{4}
\]

where the point weight descends to components by set-truncation recursion. The reciprocal in the second line needs a positivity certificate for the lower-dimensional cardinality, and that certificate depends on the definition being given. I therefore define the cardinality, the point and component weights, and their positivity proofs in a single terminating mutual recursion on the dimension. A loop type is inhabited by reflexivity, so its lower-dimensional cardinality is positive and can be inverted. At a successor every component weight is positive, and a finite sum of positive terms over a merely inhabited index set is positive, which I prove by finite-set induction. Cardinality is nonnegative for every π-finite type and zero for an empty one.

### 3.4. Invariance and stability

Proof irrelevance of `PF` makes the invariant independent of the finiteness witness. I prove equivalence invariance by recursion. An equivalence reindexes the component sum and induces actual loop equivalences that compare the lower cardinalities, and Lemma 5 compares the resulting weights. For a connected type with a given point \(x\), evaluation at the single component gives

\[
\operatorname{hcard}_{n+1}(X)=\operatorname{wt}_{n+1,X}(x),
\tag{5}
\]

and the point serves to evaluate the invariant without entering its definition. Loop translation identifies the loops at any \(p:\Omega_xX\) with the loops at reflexivity, and iterating this observation through (4) yields the reading (2) of the weights.

**Proposition 6 (dimension stability, `GenericDimensionStability`).** Raising the truncation bound preserves cardinality:

```agda
hcardN-raise : {n : ℕ} (f : PF n X)
  → hcardN (suc n) (PF-raise {n = n} f) ≡ hcardN n f
```

Moreover every contractible type has cardinality one, and a finite set has its ordinary cardinality at every level, for arbitrary supplied finiteness witnesses.

*Proof.* Raising leaves the component set unchanged and raises each loop witness recursively, so the two component sums have the same index set. At each component the weights are reciprocals of loop cardinalities that agree by the lower-dimensional instance of the proposition, and Lemma 5 makes the reciprocals agree. ∎

The same argument shows that raising preserves each component weight, and I use this in the proof of Corollary 3 (§8).

### 3.5. Agreement with the low-dimensional invariants

An earlier development, included unchanged in the artifact, treats groupoids and 2-types with separately defined finiteness records `PiFiniteGroupoid` and `PiFinite2` and invariants `hcard` and `hcard2`, given as the sums of \(1/|x=x|\) and of \(|\pi_2(X,x)|/|\pi_1(X,x)|\) over components. Geometric bridge equivalences identify `PF 1 X` with `PiFiniteGroupoid X` and `PF 2 X` with `PiFinite2 X`.

**Proposition 7 (low-dimensional agreement, `GenericLowDimensional`).** For arbitrary witnesses on both sides,

```agda
hcardN1-hcard-any : (f : PF 1 X) (g : PiFiniteGroupoid X)
  → hcardN 1 f ≡ hcard g

hcardN2-hcard2-any : (f : PF 2 X) (g : PiFinite2 X)
  → hcardN 2 f ≡ hcard2 g
```

*Proof.* In dimension one both point weights invert the same finite loop-set cardinality, and uniqueness of certified inverses identifies them. In dimension two, a bridge from the earlier development certifies that the older point weight inverts the groupoid cardinality of the loop space, and the dimension-one case identifies that cardinality with the generic one. Component induction and extensionality of finite sums finish both proofs. ∎

I prove the agreement and do not build it into `PF` or into (4). It transfers the numerical examples of §10 to the generic invariant, while definitional computations that hold for the older witnesses stay specific to those witnesses.

## 4. Proof architecture and the seed

Let \(CT(n)\) denote the specialization of \(T(n)\) to pointed connected bases. The proof has the shape

\[
T(1),\qquad
T(n)\Longrightarrow CT(n+1)\Longrightarrow T(n+1).
\tag{6}
\]

The first implication applies the lower-dimensional theorem to a family over \(\Omega_bB\), the loop-lift family of §5.1. The components of \(\Omega_bB\) are the elements of \(\pi_1(B,b)\), so this family has a disconnected base whenever the fundamental group is nontrivial. The first implication therefore needs the arbitrary-base theorem \(T(n)\), and its connected special case \(CT(n)\) would not suffice. The second implication removes the basepoint by decomposing an arbitrary base into components (§7), using a finite-indexed additivity law that I prove independently of the theorem. Neither implication is the theorem on its own, and §8 shows how a closed natural-number recursion assembles them.

For the seed, consider a π-finite groupoid \(A\) and a family \(Q:A\to\mathcal U\) of finite sets. The total \(\sum_{a:A}Q(a)\) is a π-finite groupoid and

\[
\operatorname{hcard}_1\!\left(\sum_{a:A}Q(a)\right)
 =\sum_{[a]\in\pi_0A}\frac{|Q(a)|}{|a=a|}.
\tag{7}
\]

Over a fixed component, the fiber of the component projection is the set of orbits of \((a=a)\) acting on \(Q(a)\), and automorphisms of a point of the total space correspond to stabilizers. Weighted orbit counting computes the sum of intrinsic weights over this fiber as \(|Q(a)|/|a=a|\), and finite dependent-sum reindexing assembles the local identities. I compare orbits by finite search over transporters and handle them by quotient descent, so no orbit representatives are chosen.

The module `GenericFubiniSeed` converts the actual total-finiteness witness supplied by the finite-set groupoid theorem, applies the finite-set Fubini mass law, and compares both sides with the generic invariant at dimension one. This proves `FubiniStatement ℓ 0`, the formal statement of \(T(1)\), without assuming any total cardinality or recursive Fubini premise.

## 5. The connected successor step

Assume \(T(n)\) for some \(n\geq1\). Let \(B\) be a π-finite \((n+1)\)-type with a point \(b:B\) such that \(\pi_0B\) is contractible, and let \(P:B\to\mathcal U\) be a family of π-finite \(n\)-types. The goal is to construct π-finiteness data on \(E=\sum_BP\) and to prove

\[
\operatorname{hcard}_{n+1}(E)
 =\operatorname{hcard}_n(P(b))\,
   \operatorname{hcard}_{n+1}(B).
\tag{8}
\]

### 5.1. Loop geometry and total finiteness

For \(x:P(b)\), the formalization uses the transport-lift family

\[
Q_x(p)=(\mathsf{transport}^{P}_{p^{-1}}x=x),
\qquad p:\Omega_bB,
\tag{9}
\]

where the inverse follows the left-action convention of the library. Reindexing paths in a dependent sum by loop inversion gives an equivalence

\[
\sum_{p:\Omega_bB}Q_x(p)\simeq\Omega_{(b,x)}E.
\tag{10}
\]

The base of (9) is a π-finite \(n\)-type, being a loop type of \(B\), and each \(Q_x(p)\) is a π-finite \((n-1)\)-type by Lemma 4 applied in the π-finite \(n\)-type \(P(b)\). These are exactly the hypotheses of \(T(n)\), which therefore makes the left side of (10) π-finite, and the equivalence transfers this to every loop type of the total. The total has the required truncation bound by closure of h-levels under dependent sums. Its component set is finite by the component–orbit equivalence of §6, since the fundamental group and the set of fiber components are both finite. These three constructions yield the finiteness witness `connected-total-finite`, independently of the numerical calculation that follows.

### 5.2. Lift masses and uniform loop weights

Put

\[
G=\pi_0\Omega_bB,\quad S=\pi_0P(b),\quad
D=\operatorname{hcard}_{n-1}(\Omega^2_bB),\quad
H_x=\operatorname{hcard}_{n-1}(\Omega_xP(b)).
\tag{11}
\]

The finite group \(G\) acts on the finite set \(S\) by

\[
\alpha([p])([x])=[\mathsf{transport}^{P}_{p^{-1}}x],
\tag{12}
\]

and I write \(s_x\) for the order of the stabilizer of \([x]\). Identity classes make \(|G|\) and \(s_x\) positive, and reflexivity makes \(D\) and \(H_x\) positive. The cardinality of the lift type descends to a rational function \(L_x:G\to\mathbb Q\). When \(g\) fixes \([x]\), the lift space is merely inhabited. Its cardinality then equals \(H_x\), by equivalence invariance of hom-spaces and elimination into the proposition that the two rationals are equal. When \(g\) moves \([x]\), the lift space is empty and its cardinality is zero. Decidable equality in the finite set \(S\) turns this into a computation with finite support,

\[
\sum_{g\in G}L_x(g)=s_xH_x.
\tag{13}
\]

Loop translation gives \((p=p)\simeq(\mathsf{refl}_b=\mathsf{refl}_b)\) for every \(p:\Omega_bB\), so every component of the loop base has weight \(1/D\) and

\[
\operatorname{hcard}_n(\Omega_bB)=\frac{|G|}{D}.
\tag{14}
\]

Applying \(T(n)\) to the family (9), comparing along (10), and using the uniform weight and (13) gives

\[
\operatorname{hcard}_n(\Omega_{(b,x)}E)
 =\sum_{g\in G}L_x(g)\,\frac1D
 =\frac{s_xH_x}{D},
\tag{15}
\]

and the certified inverse laws give the intrinsic point weight of the total,

\[
\operatorname{wt}_{n+1,E}(b,x)
 =\frac{D}{s_xH_x}
 =\frac{D}{s_x}\,\operatorname{wt}_{n,P(b)}(x).
\tag{16}
\]

The inference from (15) to (16) uses uniqueness of inverses of equal rational products together with the available positivity certificates, and it never requires a chosen fraction for a recursive cardinality.

## 6. Representative-free orbit assembly

### 6.1. Classifying total components

**Lemma 8 (component–orbit equivalence, `GenericMonodromy`, `ComponentOrbits`).** For a pointed connected base and a family in the same universe, with no truncation hypothesis on either, there is an equivalence

\[
e:\pi_0E\simeq S/G,
\tag{17}
\]

with basepoint law \(e([(b,x)])=[[x]]\).

*Proof.* The construction starts from a raw set quotient of \(S\) whose relation is the mere existence of a loop transporting one fiber component to another. For \((c,x):E\), connectedness supplies \(\|c=b\|\). An actual path \(q:c=b\) gives a candidate orbit \([\mathsf{transport}_q[x]]\), and two such paths \(q,r\) differ by the loop \(q^{-1}\cdot r\), so transport composition relates their candidates in the raw quotient. The candidate map is thus weakly constant into a set and factors through the truncation, and set-truncation recursion supplies the forward map. The inverse sends a fiber component to its total component at \(b\) and descends through the quotient, because loop transport yields paths between the corresponding total points; equality in sets supplies the inverse laws. Comparing the raw quotient with the finite-group orbit quotient for the action (12) gives (17). ∎

Finite search over \(G\) decides the transporter relation on \(S\), so the orbit quotient is a finite set, and this is the finiteness of total components used in §5.1. The construction produces no section of the quotient and no list of orbit representatives.

### 6.2. Descending and summing the weights

The fiber component weight \(w:S\to\mathbb Q\) defined by (4) is invariant under monodromy, because transport preserves the recursive loop cardinalities and witness independence absorbs the change of finiteness data. Let \(\overline w\) be the descended weight on orbits. Stabilizer orders descend as well, since conjugate stabilizers have the same finite cardinality, and weighted orbit–stabilizer counting gives

\[
\sum_{o\in S/G}\frac{\overline w(o)}{s(o)}
 =\frac1{|G|}\sum_{z\in S}w(z).
\tag{18}
\]

This identity follows from finite dependent-sum reindexing and the finite orbit–stabilizer equation without any choice of representatives. I extend (16) to a comparison of total component weights under \(e^{-1}\) by quotient induction followed by set-truncation induction on the fiber. The motives are equalities of rationals and hence propositions, and the basepoint law reduces the generator case to the pointwise calculation. Equations (16) to (18) now give

\[
\begin{aligned}
\operatorname{hcard}_{n+1}(E)
 &=D\sum_{o\in S/G}\frac{\overline w(o)}{s(o)}
 =\frac D{|G|}\sum_{z\in S}w(z)
 =\operatorname{hcard}_{n+1}(B)\,
   \operatorname{hcard}_n(P(b)),
\end{aligned}
\tag{19}
\]

where the last step evaluates the base by (5) as the reciprocal of (14). Commutativity gives (8).

**Proposition 9 (connected step, `fubini-to-connected-successor`).** \(T(n)\) implies \(CT(n+1)\) for every \(n\geq1\).

## 7. Arbitrary bases via components

### 7.1. Bundling before eliminating

Fix \(n\geq1\), assume \(CT(n)\), and let \(B\) be a π-finite \(n\)-type with a family \(P\) of π-finite \((n-1)\)-types. Put \(C=\pi_0B\) and, for \(c:C\),

\[
B_c=\sum_{b:B}([b]=c),\qquad
E_c=\sum_{u:B_c}P(\mathsf{fst}(u)).
\tag{20}
\]

The equality field is a proposition, so projection induces equivalences of path and loop spaces and \(B_c\) inherits the π-finiteness data of \(B\). The type \(B_c\) is merely inhabited, and its set of components is contractible, because mere paths lift through the propositional subtype and mere inhabitation can be eliminated into the proposition that \(\pi_0B_c\) is contractible. Loop-cardinality invariance, Lemma 5 and connected evaluation (5) give

\[
\operatorname{hcard}_n(B_c)=w_B(c).
\tag{21}
\]

The fiber mass \(b\mapsto\operatorname{hcard}_{n-1}(P(b))\) descends by set-truncation recursion to \(F:C\to\mathbb Q\). Given a point \(u:B_c\), the connected theorem produces the combined result

\[
\sum_{t_c:\operatorname{PF}_n(E_c)}
 \bigl(\operatorname{hcard}_n(E_c;t_c)=F(c)\,w_B(c)\bigr),
\tag{22}
\]

where the component label of \(u\) rewrites the fiber factor and (21) rewrites the base factor. The type (22) is a proposition, since `PF` is a proposition and so is equality of rationals. Eliminating the mere inhabitation of \(B_c\) into (22) therefore produces the finiteness witness and the equation together, and no point of the component is ever selected. Packaging the data with the equation before eliminating is the device that makes the whole proof representative-free, and the same pattern appears in Lemma 4 and in the lift masses of §5.2.

### 7.2. Finite-indexed additivity

**Lemma 10 (finite-indexed additivity, `GenericGeometryIndexed`, `GenericIndexedCardinality`).** For a finite set \(A\) and a family of π-finite \(n\)-types \(X_a\), the total \(\sum_{a:A}X_a\) is a π-finite \(n\)-type and

\[
\operatorname{hcard}_n\!\left(\sum_{a:A}X_a\right)
 =\sum_{a:A}\operatorname{hcard}_n(X_a).
\tag{23}
\]

*Proof.* At level zero this is closure of finite sets under dependent sums. At a successor, the equivalence \(\pi_0(\sum_AX)\simeq\sum_{a:A}\pi_0X_a\) makes the components finite. Because \(A\) is a set its loop spaces are contractible, so the path equivalence for dependent sums identifies loops in the total with loops in the fibers. The same loop equivalences compare point weights, component induction extends the comparison along the component equivalence, and finite dependent-sum reindexing gives (23). ∎

Neither module assumes a connected Fubini theorem or the general theorem, so this step introduces no circularity.

### 7.3. Completing the theorem

There is a canonical equivalence \(E\simeq\sum_{c:C}E_c\). Its forward map sends \((b,x)\) to \(([b],((b,\mathsf{refl}),x))\), and its inverse forgets the label and the equality witness. For \(q:[b]=c\), the right-inverse path varies the component label along \(q\) and fills the equality field cubically. I apply Lemma 10 to the family of components, with finiteness supplied by (22), to construct finiteness data on the split total, and I transfer them to \(E\). Equivalence invariance, (23) and the equations in (22) give

\[
\operatorname{hcard}_n(E)
 =\operatorname{hcard}_n\!\left(\sum_{c:C}E_c\right)
 =\sum_{c:C}\operatorname{hcard}_n(E_c)
 =\sum_{c:C}F(c)\,w_B(c).
\tag{24}
\]

An empty base is handled by the same construction with an empty index set, and an empty fiber contributes zero through the cardinality of the empty type.

**Proposition 11 (components to general, `connected-to-general`).** \(CT(n)\) implies \(T(n)\) for every \(n\geq1\).

## 8. The closed theorem and the bounded corollary

The module `GenericFubiniInterface` defines the componentwise fiber mass, the right-hand side of (1) and the conclusion of the theorem at each stage, within a parameter module that keeps the dependencies explicit.

```agda
module _ {ℓ : Level} (n : ℕ) {B : Type ℓ}
  (β : PF (suc n) B) (P : B → Type ℓ)
  (φ : (b : B) → PF n (P b)) where

  fiberMass : ST.∥ B ∥₂ → ℚ
  fiberMass = ST.rec isSetℚ (λ b → hcardN n (φ b))

  fubiniRHS : ℚ
  fubiniRHS = qsum (_ , PF-components {n = suc n} β)
    (λ c → Rat._·_ (fiberMass c) (componentWeightN {n = n} β c))

  FubiniConclusion : Type ℓ
  FubiniConclusion = Σ[ tf ∈ PF (suc n) (Σ B P) ]
    (hcardN (suc n) tf ≡ fubiniRHS)
```

The quantified statement at stage \(n\) is

```agda
FubiniStatement : (ℓ : Level) → ℕ → Type (ℓ-suc ℓ)
FubiniStatement ℓ n = {B : Type ℓ} (β : PF (suc n) B)
  (P : B → Type ℓ) (φ : (b : B) → PF n (P b))
  → FubiniConclusion n β P φ
```

and the module `GeneralFubini` closes the induction (6) by structural recursion on the natural number:

```agda
general-dependent-sum-theorem : {ℓ : Level} (k : ℕ)
  → FubiniStatement ℓ k
general-dependent-sum-theorem {ℓ = ℓ} zero = fubini-seed ℓ
general-dependent-sum-theorem (suc k) = connected-to-general (suc k)
  (fubini-to-connected-successor k (general-dependent-sum-theorem k))

general-dependent-sum-formula : {ℓ : Level} (k : ℕ) {B : Type ℓ}
  (β : PF (suc k) B) (P : B → Type ℓ) (φ : (b : B) → PF k (P b))
  (total-fin : PF (suc k) (Σ B P))
  → hcardN (suc k) total-fin ≡ fubiniRHS k β P φ
general-dependent-sum-formula k β P φ total-fin =
  hcardN-independent {n = suc k} total-fin
    (general-dependent-sum-theorem k β P φ .fst)
  ∙ general-dependent-sum-theorem k β P φ .snd
```

The first export returns the finiteness data of the total together with the equation, and the second extends the equation to any supplied finiteness witness on the total by proof irrelevance. The two conditional steps, Propositions 9 and 11, are discharged inside the recursion, so the exported theorem holds at a variable level and is not a finite list of low-dimensional cases.

I prove Corollary 3 in the module `GenericBoundedFubini`. An inductive relation `m ≼ n` records lower bounds on levels, and iterated raising `PF-raise*` lifts a witness along it. Proposition 6 preserves cardinality along `≼`, and the same reciprocal comparison preserves each component weight. The right-hand side of Theorem 1 at the common level therefore equals the right-hand side computed at the original levels. The statement, with comments omitted, reads

```agda
module _ {ℓ : Level} {m k n : ℕ} (pm : m ≼ n) (pk : k ≼ n) {B : Type ℓ}
  (β : PF (suc m) B) (P : B → Type ℓ) (φ : (b : B) → PF k (P b)) where

  boundedFiberMass : ST.∥ B ∥₂ → ℚ
  boundedFiberMass = ST.rec isSetℚ (λ b → hcardN k (φ b))

  boundedRHS : ℚ
  boundedRHS = qsum (_ , PF-components {n = suc m} β)
    (λ c → Rat._·_ (boundedFiberMass c) (componentWeightN {n = m} β c))
```

with the exported endpoints

```agda
  bounded-dependent-sum-theorem :
    Σ[ tf ∈ PF (suc n) (Σ B P) ] (hcardN (suc n) tf ≡ boundedRHS)

  bounded-dependent-sum-formula : (tf : PF (suc n) (Σ B P))
    → hcardN (suc n) tf ≡ boundedRHS
```

The common level \(n\) may be any bound for \(m\) and \(k\), and Proposition 6 makes the resulting cardinality independent of that choice. The module also exports the same-level case `same-level-dependent-sum-formula`, in which base and fibers are both π-finite \((m+1)\)-types. Base and fibers still lie in one universe.

## 9. Formalization design and scope

The new development consists of 24 modules and about 2,160 lines of Agda, checked with `--cubical --safe` against Agda 2.6.4.3 and version 0.7 of the Cubical library. It reuses unchanged an earlier development of 134 modules for groupoids and 2-types, which supplies the seed and the low-dimensional comparisons. On the cloud machine I used, a cold check of the closed theorem with the stability and regression modules took about 205 seconds, starting from no interface files. A cold check of the closed theorem, the low-dimensional agreement and the retained earlier roots took about 480 seconds, and a cold check of Corollary 3 with its dependency closure about 190 seconds.

Three design decisions shaped the development. I placed finite rational sums behind an `abstract` boundary, so downstream proofs see only the propositional laws of §3.1 and never unfold the enumeration-based evaluation. I handled large constructed finiteness witnesses the same way. Modules export comparison equations for them instead of exposing their records to unfolding, which keeps elaboration of the later stages manageable. The raw transport quotient of §6.1 separates the coherent topological descent from the finite counting of transporters. The certified inverse packets of §3.2 separate the existence of an inverse from any representation of it as a fraction. Together these choices trade unrestricted definitional computation for explicit propositional equalities. The trade is visible in the examples: an older witness for the Eilenberg–Mac Lane type \(K_2\) has a cardinality equation that holds by `refl`, while the generic invariant reaches the same value only through Proposition 7.

I pinned the toolchain to preserve the dependency interfaces and the witness-specific computations of the earlier development, and I have not tested compatibility with newer releases. The checks report nonfatal `UnsupportedIndexedMatch` warnings in finite-index helpers and in the Cubical library, and one redundant-import warning in an earlier module.

The formal scope is exactly that of Theorem 1 and Corollary 3, with base, fibers and total in one universe. Several geometric transfers and invariance lemmas in the artifact allow distinct universes, but I do not export a separate-universe dependent-sum formula. The homotopy-group product (2) is a mathematical reading obtained by iterating the loop calculation, and my formal comparisons with independently defined homotopy-group expressions stop at dimension two. The artifact constructs no gauge field spaces, boundary restriction maps or push–pull and gluing operators, and the motivation of §1 is not an implemented application. None of these limits adds a hypothesis to the theorem as stated.

## 10. Numerical examples

The examples below use finiteness witnesses from the earlier development. The bridge equivalences of §3.5 and the agreement of Proposition 7 identify their masses with the generic invariant. They therefore illustrate Theorem 1 at \(n=2\), and I make no claim that the older proof terms reduce definitionally as generic expressions.

### 10.1. An Eilenberg–Mac Lane example

For the Cubical Eilenberg–Mac Lane type \(K_2=\mathrm{EM}\,C_2\,2\), an independently proved equivalence \(\mathsf{Bool}\simeq\Omega^2K_2\) gives \(K_2\) mass two. The path family over \(K_2\) has groupoid fibers of mass one half and a contractible total of mass one. The constant Boolean family gives a disconnected total of mass four:

\[
1=\tfrac12\cdot2,\qquad 4=2\cdot2.
\tag{25}
\]

For the stored witness of the earlier development the base mass holds by reflexivity,

```agda
K₂-base-mass-by-refl : hcard2 K₂-finite ≡ two
K₂-base-mass-by-refl = refl
```

where `two` is `[ pos 2 / (1+ 0) ]`. This definitional equation belongs to `hcard2` and that witness; the generic invariant reaches the value through `hcardN2-hcard2-any`.

### 10.2. Tautological families and monodromy

Let \(B\) be \(\mathsf{FinSetOfCard}(\ell_0,2)\), the library model of \(\mathsf{BAut}(\mathsf{Fin}\,2)\), and let \(P(X)=\mathsf{Lift}(\mathsf{carrier}(X))\) be the tautological family, lifted into the universe of the base. Connectedness and univalence identify base loops with permutations. The base therefore has mass one half and each fiber mass two, and the total has

\[
\operatorname{hcard}_2\!\left(\sum_{X:B}P(X)\right)
 =2\cdot\tfrac12=1.
\tag{26}
\]

The loop induced by Boolean negation swaps the two fiber components under the action (12), so the family has nonconstant monodromy. The endpoints `total2-mass-one-for` and `swap-component-action-nontrivial` prove the equation for arbitrary total witnesses and the nontriviality of the action. The same interface gives a three-element tautological total of mass \(3\cdot\tfrac16=\tfrac12\), a case with fibers of cardinality three.

### 10.3. Disconnected and empty bases

For the discrete base \(\mathsf{Bool}\) with \(P(\mathsf{false})=\mathsf{Unit}\) and \(P(\mathsf{true})=\mathsf{Bool}\), both component weights are one and

\[
\operatorname{hcard}_2\!\left(\sum_{b:\mathsf{Bool}}P(b)\right)
 =1\cdot1+2\cdot1=3,
\tag{27}
\]

proved by `heterogeneous-total-mass-three-for` and `heterogeneous-total-mass-three`. For the empty base and the vacuous family, `empty-total-mass-zero-for` and `empty-total-mass-zero` give total mass zero as an empty component sum.

### 10.4. Higher homotopy and monodromy together

Take

\[
B=\mathsf{BAut}(\mathsf{Fin}\,2)\times\mathsf{Lift}\,K_2,
\qquad P(X,k)=\mathsf{Lift}(\mathsf{carrier}(X)).
\tag{28}
\]

The family is constant along \(K_2\) and has genuine monodromy along the first factor. Applying the earlier theorem to the reversed product with constant groupoid fibers and transferring along the swap of factors gives base mass \(\tfrac12\cdot2=1\), and applying it to (28) gives

\[
\operatorname{hcard}_2\!\left(\sum_{(X,k):B}P(X,k)\right)
 =2\cdot1=2,
\tag{29}
\]

for every supplied total witness, by `mixed-total-mass-two-for`. The loop \((\mathsf{swap},\mathsf{refl})\) swaps the two fiber components. Inclusion and projection of the \(K_2\) factor give a retraction on second loop spaces that preserves two distinct second-loop classes. Projection to the first factor exhibits a nonidentity first-loop class. Nontrivial \(\pi_1\), nontrivial \(\pi_2\) and component monodromy are thus certified independently of the rational mass. The example asserts no nontrivial action along \(K_2\) and no classification of the homotopy groups.

### 10.5. Uniform examples in every dimension

The module `GenericChecks` applies `general-dependent-sum-theorem k` to the Boolean family of §10.3 at every stage \(k\). It proves that both the right-hand side and the constructed total have mass three, and that the total equation holds for arbitrary witnesses. The empty-base family has mass zero at every stage. The endpoints `heterogeneous-T3-mass-three` and `empty-T3-mass-zero` instantiate these at \(k=2\), that is, for \(T(3)\). These spaces are discrete, so they exercise the closed theorem at higher indices without providing nontrivial third homotopy. Unit and Boolean types have masses one and two at every level.

## 11. Conclusion

The dependent-sum formula for homotopy cardinality can be derived constructively for every truncation level without choosing points, orbits or fractions. Two conditions make this possible: the induction is carried for arbitrary bases, and every elimination of mere existence targets a proposition that already contains the equation to be proved. Three extensions seem natural to me. A separate-universe version needs mostly bookkeeping, since much of the geometry already crosses universes. A formal general-\(n\) comparison with the homotopy-group product (2) would complete the link with the classical definition. The most interesting direction formalizes restriction maps between finite mapping spaces, so that Corollary 3 becomes an actual computation of finite gauge-theoretic masses rather than a motivating analogy.

## Use of AI tools

I used AI systems throughout this work, and the arrangement matters for what the artifact certifies. The formalization was developed on a cloud computer provided by Manus. That computer hosts the Agda backend of AgdaLab (agdalab.dev), a browser-based Agda environment that I built, and the backend runs the pinned Agda 2.6.4.3 against the Cubical 0.7 sources described in Appendix A. Agents worked on this machine in a loop of proposing code, running the type checker and reading its errors. I inspected and checked modules interactively in AgdaLab, against the same compiler and library.

Two agentic systems did most of the drafting. Manus AI, the agent that operates the computer, assisted with Agda development and debugging, with locating and analysing sources and references, and with drafting and revising earlier versions of the text. Claude (Anthropic), connected to the same computer, reviewed the manuscript editorially and revised the exposition into its present form. It also wrote the bounded-level module `GenericBoundedFubini`, ran the replay of it reported in Appendix A.2 and prepared the LaTeX source. I directed the work, chose the results to pursue and decided what the paper claims.

No proof step rests on the word of an AI system. Every result stated here is established by Agda's type checker under `--cubical --safe`, which excludes postulates and pragmas that bypass the checker. The checked sources are recorded by hash in the artifact. A reader who trusts none of the tools named above can rerun the checks with `REPLAY.py` and an independently installed Agda. What the type checker cannot certify is that the Agda statements say what the text says. That correspondence is argued through the excerpts quoted in §§2, 3, 8 and 10, and responsibility for it, for the prose, and for the attribution of results to the cited works is mine.

## Appendix A. Proof artifact and reproduction

### A.1. Source map

The local proof modules use `--cubical --safe`. `GenericFinite` defines recursive finiteness, raising and Lemma 4. `GenericRational`, `GenericPositiveSum` and `GenericCardinality` construct certified inversion, finite-sum positivity and the terminating invariant. `GenericGeometryBridges` and `GenericLowDimensional` compare the earlier predicates and invariants (Proposition 7), and `GenericDimensionStability` proves Proposition 6.

`GenericFubiniInterface` states the stage interfaces, and `GenericFubiniSeed` proves \(T(1)\). `GenericMonodromy` and `ComponentOrbits` construct the representative-free component–orbit equivalence (Lemma 8). `GenericLoopGeometry`, `GenericLiftMass`, `GenericLoopWeights`, `GenericSupportSum` and `GenericUnitArithmetic` provide the successor calculation assembled in `GenericConnectedStep` (Proposition 9). `GenericGeometryComponents` and `GenericComponentsCardinality` handle the geometry and mass of components, `GenericGeometryIndexed` and `GenericIndexedCardinality` prove Lemma 10, and `GenericDisconnected` proves Proposition 11. `GeneralFubini` closes the recursion, `GenericBoundedFubini` proves Corollary 3, and `GenericChecks` contains the uniform examples of §10.5. The earlier development of 134 modules and two reproduction umbrellas is included unchanged.

### A.2. Reproduction

The development is pinned to Agda 2.6.4.3 and to the Cubical library 0.7 at commit `d69d74c8da03c70325718f96d578d51b622e1dbf`, whose sources are included in the artifact. Each check copies the sources to a fresh directory, starts with no interface files, isolates `HOME`, disables library resolution, and runs `agda --cubical --safe --no-libraries --ignore-interfaces`. A replay of `GeneralFubini`, `GenericLowDimensional` and an umbrella of fifteen retained earlier roots completed with exit status zero, as did a separate replay of `GenericChecks`. A replay of `GenericBoundedFubini` by `REPLAY.py` itself, whose dependency closure contains `GeneralFubini` and the whole of the theorem, also completed with exit status zero. The artifact includes commands, source hashes and complete logs, together with a script `REPLAY.py` that accepts an independently installed Agda 2.6.4.3. These checks isolate the sources from cached interfaces and libraries; they do not bootstrap the compiler or fix the operating system image.

### A.3. Availability

The formalization, including the pinned Cubical library sources, the replay script and the logs of the checks described in §A.2, is archived on Zenodo at <https://doi.org/10.5281/zenodo.24619560> under the MIT License. The bundled Cubical library sources keep their own MIT licence and copyright notices.

## References

1. Andrés Ortiz-Muñoz. *Homotopy Cardinality and Entropy*. arXiv:2501.10672, first posted 2025; version 4, 13 March 2026. [Version cited](https://arxiv.org/abs/2501.10672v4). DOI: [10.48550/arXiv.2501.10672](https://doi.org/10.48550/arXiv.2501.10672).

2. Egbert Rijke, Elisabeth Stenholm, Jonathan Prieto-Cubides, Fredrik Bakke, and contributors. *The agda-unimath library*. Software snapshot, 2026, commit `75518656f287c203b41cb7f71df46e02b987a084`, dated 18 October 2026 UTC; inspected 11 November 2026. [Source revision](https://github.com/UniMath/agda-unimath/tree/75518656f287c203b41cb7f71df46e02b987a084).

3. Mathieu Anel. *The category of π-finite spaces*. arXiv:2107.02082, first posted 2021; version 4, 3 March 2025. [Version cited](https://arxiv.org/abs/2107.02082v4). DOI: [10.48550/arXiv.2107.02082](https://doi.org/10.48550/arXiv.2107.02082).

4. The Agda Community. *Cubical Agda Library*. Version 0.7, 12 February 2024, commit `d69d74c8da03c70325718f96d578d51b622e1dbf`. Includes the modules `Cubical.Data.FinSet.Cardinality` and `Cubical.Data.FinSet.FiniteChoice`. [Source revision](https://github.com/agda/cubical/tree/d69d74c8da03c70325718f96d578d51b622e1dbf).

5. Michael Hedberg. A coherence theorem for Martin-Löf's type theory. *Journal of Functional Programming* **8**(4), 413–436, 1998. DOI: [10.1017/S0956796898003153](https://doi.org/10.1017/S0956796898003153).

6. John C. Baez and James Dolan. From Finite Sets to Feynman Diagrams. In Björn Engquist and Wilfried Schmid, editors, *Mathematics Unlimited — 2001 and Beyond*, pp. 29–50. Springer, Berlin, Heidelberg, 2001. DOI: [10.1007/978-3-642-56478-9_3](https://doi.org/10.1007/978-3-642-56478-9_3).

7. Imma Gálvez-Carrillo, Joachim Kock, and Andrew Tonks. Homotopy linear algebra. *Proceedings of the Royal Society of Edinburgh: Section A Mathematics* **148**(2), 293–325, 2018. DOI: [10.1017/S0308210517000208](https://doi.org/10.1017/S0308210517000208).

8. Robbert Dijkgraaf and Edward Witten. Topological gauge theories and group cohomology. *Communications in Mathematical Physics* **129**(2), 393–429, 1990. DOI: [10.1007/BF02096988](https://doi.org/10.1007/BF02096988).

9. João Faria Martins and Timothy Porter. On Yetter's Invariant and an Extension of the Dijkgraaf-Witten Invariant to Categorical Groups. *Theory and Applications of Categories* **18**, no. 4, 118–150, 2007. [Official journal record](https://www.tac.mta.ca/tac/volumes/18/4/18-04abs.html). Theorem 1.21, equation 8, in the inspected [preprint version 2](https://arxiv.org/abs/math/0608484v2), 21 December 2006, gives the mapping-space 2-type weight formula; Section 2 treats twisting separately.

10. Frank Quinn. Lectures on axiomatic topological quantum field theory. In Daniel S. Freed and Karen K. Uhlenbeck, editors, *Geometry and Quantum Field Theory*, *IAS/Park City Mathematics Series*, vol. 1, pp. 323–453. American Mathematical Society, Providence, RI, 1995. DOI: [10.1090/pcms/001/05](https://doi.org/10.1090/pcms/001/05).

11. João Faria Martins and Timothy Porter. *A categorification of Quinn's finite total homotopy TQFT with application to TQFTs and once-extended TQFTs derived from strict omega-groupoids*. arXiv:2301.02491, first posted 2023; version 2, 29 May 2025. [Version cited](https://arxiv.org/abs/2301.02491v2). DOI: [10.48550/arXiv.2301.02491](https://doi.org/10.48550/arXiv.2301.02491). Definition 13, Lemma 47, §1.3, and §3.7.3 give the accessible primary reconstruction of Quinn's finite-total-homotopy construction and finite-CW mapping-space finiteness.

12. Hisham Sati and Urs Schreiber. *A Global Model Structure for \(\mathbb K\)-Linear ∞-Local Systems*. arXiv:2604.05671, version 1, 7 April 2026. [Version cited](https://arxiv.org/abs/2604.05671v1). DOI: [10.48550/arXiv.2604.05671](https://doi.org/10.48550/arXiv.2604.05671).

13. Hisham Sati and Urs Schreiber. Complete Topological Quantization of Higher Gauge Fields. *SciPost Physics Lecture Notes* **127**, 2026. DOI: [10.21468/SciPostPhysLectNotes.127](https://doi.org/10.21468/SciPostPhysLectNotes.127). Inspected [preprint version 2](https://arxiv.org/abs/2512.12431v2), 8 April 2026; first posted 2025.

14. The Univalent Foundations Program. *Homotopy Type Theory: Univalent Foundations of Mathematics*. Institute for Advanced Study, 2013. arXiv:1308.0729. [Book website](https://homotopytypetheory.org/book).

15. Andrea Vezzosi, Anders Mörtberg, and Andreas Abel. Cubical Agda: A dependently typed programming language with univalence and higher inductive types. *Journal of Functional Programming* **31**, e8, 2021. DOI: [10.1017/S0956796821000034](https://doi.org/10.1017/S0956796821000034). Conference version in *Proceedings of the ACM on Programming Languages* **3** (ICFP), 2019, DOI: [10.1145/3341691](https://doi.org/10.1145/3341691).

16. Nicolai Kraus, Martín Hötzel Escardó, Thierry Coquand, and Thorsten Altenkirch. Notions of anonymous existence in Martin-Löf type theory. *Logical Methods in Computer Science* **13**(1:15), 1–36, 2017. DOI: [10.23638/LMCS-13(1:15)2017](https://doi.org/10.23638/LMCS-13(1:15)2017).
