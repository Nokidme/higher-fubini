# A Dependent-Sum Formula for Intrinsic Homotopy Cardinality of Finite Types in Cubical Agda

## Abstract

We formalize a dependent-sum formula for intrinsic homotopy cardinality in Cubical Agda, uniformly in the truncation dimension. For every \(n\geq1\), let \(B\) be a π-finite \(n\)-type and \(P:B\to\mathcal U\) a family of π-finite \((n-1)\)-types, all in the same universe \(\mathcal U\). Then \(E=\sum_{b:B}P(b)\) is a π-finite \(n\)-type and \(\operatorname{hcard}_n(E)=\sum_{c\in\pi_0B}F(c)w_B(c)\), where \(F([b])=\operatorname{hcard}_{n-1}(P(b))\) and \(w_B([b])=1/\operatorname{hcard}_{n-1}(\Omega_bB)\). Neither bases nor fibers need be connected or inhabited. The invariant is defined recursively from finite-set cardinality by finite summation and positive rational inversion. The proof proceeds from finite-set Fubini over groupoids by a loop-lift induction, weighted orbit counting, and component decomposition. It chooses no orbit or component representatives: finiteness and the cardinality equation are combined in a proposition before eliminating mere inhabitation. Explicit compatibility theorems recover the earlier groupoid and 2-type invariants, supporting examples with higher homotopy and nontrivial monodromy. The numerical identity is classical; the formal theorem concerns its constructive derivation for independently defined intrinsic rational invariants.

## 1. Introduction and previous work

Homotopy cardinality weights finite counting by symmetries. A connected finite groupoid contributes the reciprocal of its automorphism-group order; a connected π-finite 2-type contributes \(|\pi_2|/|\pi_1|\). In higher dimensions these weights alternate between reciprocals and ordinary factors.

For a finite group \(G\), the partition function of two-dimensional untwisted Dijkgraaf–Witten theory on a closed surface \(\Sigma\), with homotopy-mass normalization, is the groupoid cardinality of principal \(G\)-bundles, equivalently \(\operatorname{hcard}_1\operatorname{Map}(\Sigma,BG)\). [8] [11] For a finite 2-group \(\mathcal G\), the field space \(X=\operatorname{Map}(\Sigma,B\mathcal G)\) is a π-finite 2-type, with mass \(\sum_{[f]\in\pi_0X}|\pi_2(X,f)|/|\pi_1(X,f)|\), a 2-type instance of Quinn’s finite-total-homotopy construction. [9] [10] [11] A dependent-sum formula provides numerical integration in stages for a field projection satisfying its finiteness and fiber-dimension hypotheses; this is not by itself a verification of TQFT gluing.

**Theorem 1 (dependent sums).** For every integer \(n\geq1\), let \(B:\mathcal U\) be a π-finite \(n\)-type and \(P:B\to\mathcal U\) a family of π-finite \((n-1)\)-types. The base, fibers, and dependent total lie in the same universe \(\mathcal U\). The base need not be pointed or connected, the fibers need not be connected, and empty bases and fibers are permitted. Then \(E=\sum_{b:B}P(b)\) is a π-finite \(n\)-type and

\[
\operatorname{hcard}_n(E)
 =\sum_{c\in\pi_0B}F(c)w_B(c),
\qquad F([b])=\operatorname{hcard}_{n-1}(P(b)).
\tag{1}
\]

The component weight is determined pointwise by

\[
w_B([b])
 =\frac{1}{\operatorname{hcard}_{n-1}(\Omega_bB)}
 =\prod_{i=1}^{n}|\pi_i(B,b)|^{(-1)^i}.
\tag{2}
\]

Here π-finiteness means finite components and finite homotopy groups, with the stated truncation bound; in the formalization it is encoded recursively by finite loop types. The product in (2) is the usual homotopy-group interpretation of the recursive weight. The displayed functions on components are obtained by descent, not by selecting points in components. An empty component set gives the empty sum, zero.

Baez and Dolan describe the alternating-product invariant and connected-base multiplicativity. Gálvez-Carrillo, Kock and Tonks give a finite-space treatment and the fiberwise formula \(|E|=\sum_{[b]\in\pi_0B}|E_b|\,|B_{[b]}|\). In their journal version, Lemma 3.4 gives connected multiplicativity, Lemma 3.5 gives the fiberwise formula, and Lemma 3.10 identifies component weight with reciprocal loop cardinality. Their classical result admits finite ∞-groupoid fibers without the adjacent-dimension restriction in Theorem 1. We do not claim numerical priority for (1). [6] [7]

Ortiz-Muñoz’s Theorem 3.4, credited to Omer Cantor, proves a dependent-sum formula for a 1-truncated base under bounded-truncation and decidable-equality hypotheses on the fibers. Its proof explicitly chooses a set `Y_x⊆P_x` of orbit representatives. The decision needed in its stabilizer-counting step is equality of transported fiber components. Decidable equality of the fiber type itself implies sethood by Hedberg’s theorem, making the stated bounded-truncation condition redundant. Our proof instead derives decidable component equality from finiteness and uses proposition-valued elimination to compare the masses of merely equivalent hom-spaces. Theorem 1 addresses, for π-finite types with the indicated dimension bounds, the higher-base question in Remark 3.5 and the Discussion. [1] [5]

The contributions are:

1. A constructive proof of (1) for every \(n\geq1\), using recursive geometric finiteness and intrinsic rational cardinality rather than a cardinality law supplied as an assumption.
2. Removal of the predecessor’s assumed decidable fiber identity and chosen orbit representatives: finite component equality is derived, and representative-sensitive data are eliminated only with the required propositional or set-valued coherence.
3. A Cubical Agda proof artifact whose main exported theorem has a genuinely variable natural-number dimension, with explicit low-dimensional compatibility and a separate formula for arbitrary total-finiteness witnesses.
4. Concrete examples recovering groupoid and 2-type masses, including nonconstant monodromy and a mixed example with nontrivial first and second homotopy, together with dimension stability and disconnected and empty-base regressions at every stage.

Dependent-sum π-finiteness closure has direct antecedents: agda-unimath proves it for truncated π-finite types at separate universe levels, and Anel establishes closure properties of π-finite spaces. [2] [3] agda-unimath also formalizes finite-set cardinality and dependent-sum counting. In the cited snapshot, we did not locate a rational-valued homotopy or groupoid cardinality or a dependent-sum formula for such an invariant; the species documentation mentions groupoid cardinality informally. This source comparison is snapshot-specific and establishes no first-formalization claim. Our numerical development uses Cubical’s finite-cardinality and finite-choice infrastructure. [4]

Sati and Schreiber place mapping-space sectors of higher gauge theories and their quantization in the framework of linear ∞-local systems. [12] [13] This provides a wider context for numerical integration over field spaces while distinguishing rational homotopy mass from the linear quantization constructions.

## 2. Recursive finiteness and intrinsic cardinality

### 2.1. Geometric finite data

We use univalence, function extensionality, propositional and set truncations, and Cubical’s higher inductive constructions. Write \(\pi_0X\) for set truncation, denoted `ST.∥ X ∥₂` in Agda. The prose uses the HoTT convention of \(n\)-types; an \(n\)-type has Agda h-level \(n+2\). Thus the subscript on set truncation is an h-level index, not the homotopy dimension.

The predicate `PF n X` is defined recursively. At dimension zero it is finite-set structure. At a successor it supplies the truncation bound, finite components, and recursively finite loops. The source definition is:

```agda
PF : (n : ℕ) (X : Type ℓ) → Type ℓ
PF zero X = isFinSet X
PF (suc n) X = isOfHLevel (suc (suc (suc n))) X ×
  (isFinSet ST.∥ X ∥₂ × ((x : X) → PF n (x ≡ x)))
```

Every `PF n X` is a proposition. Its fields contain geometric finite data, not a numerical equation. Equivalences transfer the truncation bound, components, and loops recursively; this transfer does not rely on transporting a cardinality formula.

A finite-set structure gives a natural number \(r\) and merely an equivalence with `Fin r`. Finite rational sums are first evaluated along an explicit enumeration. Reindexing invariance makes this evaluation weakly constant, permitting coherent `PT.rec→Set` elimination of a mere enumeration into the set of rationals. The resulting sum has extensionality, equivalence reindexing, and finite dependent-sum reindexing laws.

Finite component sets also supply exactly the decisions needed for hom-spaces. For \(x,y:X\) and `PF (suc n) X`, decide \([x]=[y]\) in \(\pi_0X\). In the positive case, this supplies only a mere path; concatenation with a path compares \((x=y)\) with \((x=x)\), and truncation elimination into the proposition `PF n (x ≡ y)` proves finiteness. In the negative case the hom-space is empty. Thus the exported `PF-hom` does not choose a path or assume decidable identity in \(X\).

### 2.2. Positive rational inversion

The recursive invariant must invert loop cardinalities without choosing fraction representatives. For \(q:\mathbb Q\), `Positive q` is the propositional truncation of a representation \(q=a/d\) with \(a>0\) and positive natural denominator \(d\). The target of elimination is a certified inverse packet:

\[
\operatorname{CertifiedInverse}(q)
 =\sum_{r:\mathbb Q}(qr=1)\times\operatorname{Positive}(r).
\tag{3}
\]

Commutative-monoid algebra proves that any two right inverses of \(q\) agree. Equality in \(\mathbb Q\) and positivity are propositions, so the whole packet (3) is a proposition. An explicit positive fraction has an explicit positive inverse. Eliminating a mere positive representation into (3), then projecting its rational field, defines `reciprocal`. It satisfies the inverse law, positivity, proof independence, and congruence. No rational inverse axiom or choice of fraction is assumed.

### 2.3. Definition, positivity, and invariance

For finite structures \(f\), define

\[
\begin{aligned}
\operatorname{hcard}_0(X;f)&=|X|\quad\text{in }\mathbb Q,\\
\operatorname{wt}_{n+1,X}(x;f)
 &=\frac{1}{\operatorname{hcard}_n(\Omega_xX;f_x)},\\
\operatorname{hcard}_{n+1}(X;f)
 &=\sum_{c\in\pi_0X}\operatorname{wt}_{n+1,X}(c;f).
\end{aligned}
\tag{4}
\]

The point weight descends by set-truncation recursion. The cardinality, point and component weights, and their positivity proofs are defined in a terminating mutual recursion on the dimension. A loop type is inhabited by reflexivity, so its lower-dimensional cardinality is positive and can be inverted. At a successor, all component weights are positive, and a finite sum of positive weights is positive when its index set is merely inhabited. The finite-sum positivity lemma is proved by finite-set induction. Cardinality is nonnegative for every finite type and zero for an empty type.

Proof irrelevance of `PF` gives independence from finite witnesses. Equivalence invariance is proved recursively: component equivalences reindex the sum, actual loop equivalences compare the lower cardinalities, and certified reciprocal congruence compares weights. For a connected type with a supplied point \(x\), singleton-component evaluation gives

\[
\operatorname{hcard}_{n+1}(X)
 =\operatorname{wt}_{n+1,X}(x).
\tag{5}
\]

The point evaluates the invariant but is not part of its definition. Loop translation identifies the loops at any \(p:\Omega_xX\) with the loops at reflexivity. Iterating this observation and (4) yields the alternating-product interpretation in (2). The formal dependent-sum theorem is stated for the recursive invariant itself.

The invariant is stable when the truncation bound is raised. `GenericDimensionStability` proves

```agda
hcardN-raise : {n : ℕ} (f : PF n X)
  → hcardN (suc n) (PF-raise {n = n} f) ≡ hcardN n f
```

The proof compares component weights using the lower-dimensional stability equation and certified reciprocal congruence. The same module proves that every contractible type has mass one and that a finite set has its ordinary finite cardinality at every dimension, for arbitrary supplied finite witnesses. Thus raising the bound does not introduce a different numerical invariant.

### 2.4. Low-dimensional compatibility

Geometric bridge equivalences identify `PF 1 X` with the earlier `PiFiniteGroupoid X`, and `PF 2 X` with `PiFinite2 X`. The earlier invariants are independently defined as the sums of \(1/|x=x|\) and \(|\pi_2(X,x)|/|\pi_1(X,x)|\), respectively. Certified inverse uniqueness and finite-sum extensionality prove compatibility, rather than installing it in `PF` or in (4). In the source’s notation, the witness-independent comparison endpoints are:

```agda
hcardN1-hcard-any : (f : PF 1 X) (g : PiFiniteGroupoid X)
  → hcardN 1 f ≡ hcard g

hcardN2-hcard2-any : (f : PF 2 X) (g : PiFinite2 X)
  → hcardN 2 f ≡ hcard2 g
```

In dimension one, both point weights invert the same finite loop-set cardinality. In dimension two, the earlier recursive-weight bridge certifies that the older point weight inverts groupoid loop cardinality; the dimension-one comparison then identifies it with the generic inverse. Component induction and sum extensionality finish the proofs. These equalities transfer the numerical examples in §8 to `hcardN`, without transferring witness-specific definitional reduction claims.

## 3. Proof architecture and the seed

Let \(T(n)\), for \(n\geq1\), denote Theorem 1 in dimension \(n\), and let \(CT(n)\) denote its pointed connected-base specialization. The induction has the form

\[
T(1),\qquad
T(n)\Longrightarrow CT(n+1)\Longrightarrow T(n+1).
\tag{6}
\]

The first implication applies the lower-dimensional *arbitrary-base* theorem to a loop-lift family. The loop base need not be connected. The second implication removes component points and uses independently proved finite-indexed additivity. Neither implication alone is the closed theorem; §7 shows their assembly by natural-number recursion.

For the seed, a π-finite groupoid \(A\) and a family of finite sets \(Q:A\to\mathcal U\) have a π-finite groupoid total and

\[
\operatorname{hcard}_1\!\left(\sum_{a:A}Q(a)\right)
 =\sum_{[a]\in\pi_0A}\frac{|Q(a)|}{|a=a|}.
\tag{7}
\]

Locally, the fiber of the component projection is the orbit set of \((a=a)\) acting on \(Q(a)\), and total automorphisms are equivalent to stabilizers. Finite-action mass counting computes the sum of intrinsic weights over this component fiber as \(|Q(a)|/|a=a|\). Finite dependent-sum reindexing assembles these local identities. The constructions use finite transporter search and quotient descent, not chosen orbit representatives.

`GenericFubiniSeed` converts the actual total-finiteness witness from `FiniteSetGroupoidFubini`, applies `FiniteSetFubiniMass.finite-set-fubini-mass`, and compares both sides with the generic dimension-one invariant and summands. It thereby proves `FubiniStatement ℓ 0`, the code’s stage-zero representation of \(T(1)\). No total cardinality or recursive Fubini premise is assumed in the seed.

## 4. The connected successor step

Assume \(T(n)\) for \(n\geq1\). Let \(B\) be a π-finite \((n+1)\)-type, let \(b:B\), assume \(\pi_0B\) is contractible, and let \(P:B\to\mathcal U\) have π-finite \(n\)-type fibers. We will construct finite data on \(E=\sum_BP\) and prove

\[
\operatorname{hcard}_{n+1}(E)
 =\operatorname{hcard}_n(P(b))\,
   \operatorname{hcard}_{n+1}(B).
\tag{8}
\]

### 4.1. Loop geometry and total finiteness

For \(x:P(c)\), the implementation uses the inverse-oriented transport-lift family

\[
Q_x(p)=(\mathsf{transport}^{P}_{p^{-1}}x=x),
\qquad p:c=c.
\tag{9}
\]

The inverse is dictated by the library’s left-action convention. Reindexing ordinary dependent-sum paths by loop inversion gives

\[
\sum_{p:c=c}Q_x(p)\simeq\Omega_{(c,x)}E.
\tag{10}
\]

The base of (9) is a π-finite \(n\)-type because it is a loop type of \(B\). Each lift type is a π-finite \((n-1)\)-type by `PF-hom` in the π-finite \(n\)-type \(P(c)\). Thus these are exactly the hypotheses of \(T(n)\). Applying the induction hypothesis constructs π-finiteness of the left-hand side of (10), then the equivalence transfers it to every total loop type.

The total has the required truncation bound by dependent-sum h-level closure. Its components are finite by the monodromy-orbit equivalence of §5, since both the fundamental group \(\pi_0\Omega_bB\) and fiber component set are finite. These three geometric constructions yield `connected-total-finite` independently of the subsequent scalar calculation.

### 4.2. Lift masses and uniform loop weights

Put

\[
G=\pi_0\Omega_bB,\quad S=\pi_0P(b),\quad
D=\operatorname{hcard}_{n-1}(\Omega^2_bB),\quad
H_x=\operatorname{hcard}_{n-1}(\Omega_xP(b)).
\tag{11}
\]

The finite group \(G\) acts on \(S\) by

\[
\alpha([p])([x])=[\mathsf{transport}^{P}_{p^{-1}}x].
\tag{12}
\]

Write \(s_x\) for the stabilizer order of \([x]\). Identity classes make \(|G|\) and \(s_x\) positive; reflexivity makes \(D\) and \(H_x\) positive. The lift cardinality descends to a rational function \(L_x:G\to\mathbb Q\). If \(g\) fixes \([x]\), mere inhabitation of the lift space gives its cardinality equal to \(H_x\), by hom-space equivalence invariance and proposition-valued elimination. If \(g\) moves \([x]\), the lift space is empty and its mass is zero. Decidable equality in the finite set \(S\) makes this a finite support computation:

\[
\sum_{g\in G}L_x(g)=s_xH_x.
\tag{13}
\]

Loop translation gives \((p=p)\simeq(\mathsf{refl}_b=\mathsf{refl}_b)\) for every \(p:b=b\). Consequently every component of the loop base has weight \(1/D\), and

\[
\operatorname{hcard}_n(\Omega_bB)=\frac{|G|}{D}.
\tag{14}
\]

Apply \(T(n)\) to (9), compare along (10), and use the uniform weight and (13). The result is

\[
\operatorname{hcard}_n(\Omega_{(b,x)}E)
 =\sum_{g\in G}L_x(g)\frac1D
 =\frac{s_xH_x}{D}.
\tag{15}
\]

The certified inverse laws now give the intrinsic total point weight

\[
\operatorname{wt}_{n+1,E}(b,x)
 =D\left(\frac1{s_x}\operatorname{wt}_{n,P(b)}(x)\right).
\tag{16}
\]

This inference uses uniqueness of inverses of equal rational products, with the available positive certificates. In particular, it does not require a chosen fraction for any recursive cardinality.

## 5. Representative-free orbit assembly

### 5.1. Classifying total components

For a pointed connected base and a same-universe family, before imposing any truncation bound, there is an equivalence

\[
e:\pi_0E\simeq S/G.
\tag{17}
\]

Its construction starts with the raw set quotient whose relation is mere existence of a loop transporting one fiber component to another. For \((c,x):E\), connectedness supplies \(\|c=b\|_1\). An actual path \(q:c=b\) gives a candidate orbit \([\mathsf{transport}_q[x]]\). Two such paths \(q,r\) differ by \(q^{-1}\!\cdot r\); transport composition shows that their candidates are related in the raw quotient. Coherent `PT.rec→Set` therefore removes the mere path into the orbit set. Set-truncation recursion supplies the forward map in (17).

The inverse sends a base-fiber component to its total component at \(b\) and descends through the transport quotient. Loop transport yields paths between total points; equality in sets supplies the inverse laws. Comparing the raw quotient with the inverse-oriented finite-group orbit quotient gives (17) with the convention (12). Its basepoint law is \(e([(b,x)])=[[x]]\).

Finite search over \(G\) decides the transporter relation on \(S\), so the orbit quotient is finite. This proves the total-component finiteness used in §4. It does not construct a section of the quotient or an orbit representative list.

### 5.2. Descending and summing the weights

The fiber component weight \(w:S\to\mathbb Q\), defined by (4), is monodromy-invariant: transport preserves the recursive loop cardinalities, and witness independence removes changes in finite structure. Let \(\overline w\) be its descended orbit weight. Stabilizer order likewise descends, since conjugate stabilizers have the same finite cardinality. Weighted orbit–stabilizer counting gives

\[
\sum_{o\in S/G}\frac{\overline w(o)}{s(o)}
 =\frac1{|G|}\sum_{z\in S}w(z).
\tag{18}
\]

This identity follows from finite dependent-sum reindexing and the finite orbit–stabilizer equation, without choosing representatives. Quotient induction followed by fiber set-truncation induction extends (16) to the comparison of total component weights under \(e^{-1}\). The motives are equalities of rationals and hence propositions; the basepoint law reduces the generator case to the pointwise calculation.

Equations (16)–(18) now yield

\[
\begin{aligned}
\operatorname{hcard}_{n+1}(E)
 &=D\sum_{o\in S/G}\frac{\overline w(o)}{s(o)}\\
 &=\frac D{|G|}\sum_{z\in S}w(z)\\
 &=\operatorname{hcard}_{n+1}(B)\,
   \operatorname{hcard}_n(P(b)).
\end{aligned}
\tag{19}
\]

The final base scalar is the reciprocal of (14), evaluated using connectedness and (5). Commutativity gives (8). The connected successor theorem thus follows from the full theorem at the strictly lower dimension.

## 6. Arbitrary bases via components

### 6.1. Component results are propositions

Assume the connected theorem at a fixed dimension \(n\geq1\). Let \(B\) be a π-finite \(n\)-type with π-finite \((n-1)\)-type fibers, and put \(C=\pi_0B\). Define

\[
B_c=\sum_{b:B}([b]=c),\qquad
E_c=\sum_{u:B_c}P(\mathsf{fst}(u)).
\tag{20}
\]

The equality field is a proposition. Projection induces actual path-space and loop-space equivalences, so each \(B_c\) inherits the recursive finite data of \(B\). It is merely inhabited, and its component set is contractible: mere paths lift through the propositional subtype, and mere inhabitation is eliminated into the proposition asserting contractibility of its set truncation. Loop-cardinality invariance, reciprocal congruence, and connected evaluation give

\[
\operatorname{hcard}_n(B_c)=w_B(c).
\tag{21}
\]

The fiber mass function \(b\mapsto\operatorname{hcard}_{n-1}(P(b))\) descends as `ST.rec isSetℚ` to \(F:C\to\mathbb Q\). A supplied \(u:B_c\) lets the connected theorem construct the combined result

\[
\sum_{t_c:\operatorname{PF}_n(E_c)}
 \bigl(\operatorname{hcard}_n(E_c;t_c)=F(c)w_B(c)\bigr).
\tag{22}
\]

The component label of \(u\) rewrites the fiber factor, and (21) rewrites the base factor. Crucially, (22) is a proposition: the finite-structure predicate is a proposition and so is rational equality. Eliminating the mere inhabitation of \(B_c\) into (22) produces finiteness and the equation together. No component point is selected.

### 6.2. Independent finite-indexed additivity

For a finite set \(A\) and π-finite \(n\)-types \(X_a\), we independently construct finite data on \(\sum_{a:A}X_a\) and prove

\[
\operatorname{hcard}_n\!\left(\sum_{a:A}X_a\right)
 =\sum_{a:A}\operatorname{hcard}_n(X_a).
\tag{23}
\]

For geometry, finite-set dependent-sum closure is the zero-dimensional case; at successors, the component equivalence \(\pi_0(\sum_AX)\simeq\sum_{a:A}\pi_0X_a\) constructs finite components. Since \(A\) is a set, its identity loop at any index is contractible, and the dependent-sum path equivalence identifies total loops with fiber loops. These equivalences supply the recursive finite loop data.

For cardinality, the same loop equivalences compare point weights. Component induction extends the comparison to the displayed component equivalence, and finite dependent-sum reindexing gives (23). The modules `GenericGeometryIndexed` and `GenericIndexedCardinality` assume neither a connected Fubini theorem nor the general theorem, so this step is not circular.

### 6.3. Completing the theorem

There is a canonical equivalence \(E\simeq\sum_{c:C}E_c\). Its forward map sends \((b,x)\) to \(([b],((b,\mathsf{refl}),x))\); the inverse forgets the label and equality witness. The right-inverse path for \(q:[b]=c\) varies the component label along \(q\) and fills the equality field cubically.

Finite-indexed closure using (22) constructs finite data on the split total and transfers them to \(E\). Equivalence invariance, (23), and the equations in (22) give

\[
\operatorname{hcard}_n(E)
 =\operatorname{hcard}_n\!\left(\sum_{c:C}E_c\right)
 =\sum_{c:C}\operatorname{hcard}_n(E_c)
 =\sum_{c:C}F(c)w_B(c).
\tag{24}
\]

The empty base uses this same construction with an empty component index set. Empty fibers contribute zero through the already defined empty-type cardinality.

## 7. Exported theorem and implementation design

The code indexes stages by \(k\geq0\): stage \(k\) is \(T(k+1)\), with `PF (suc k)` on the base and `PF k` on fibers. `GenericFubiniInterface` defines the componentwise fiber mass, the right-hand side, and the conclusion as follows; the surrounding parameter module is retained to make the dependencies explicit.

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

The quantified statement is authentic source syntax:

```agda
FubiniStatement : (ℓ : Level) → ℕ → Type (ℓ-suc ℓ)
FubiniStatement ℓ n = {B : Type ℓ} (β : PF (suc n) B)
  (P : B → Type ℓ) (φ : (b : B) → PF n (P b))
  → FubiniConclusion n β P φ
```

The main root `GeneralFubini` closes (6) by recursion on the natural number. The following declarations and bodies are taken directly from that module, with imports omitted:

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

The first endpoint returns actual finite geometry and its scalar equation. The second extends the equation to any supplied total-finiteness witness using proof irrelevance. The conditional interfaces are `fubini-to-connected-successor`, from stage \(k\) to the connected result at stage \(k+1\), and `connected-to-general`, at a fixed stage. The closed root discharges both premises; it is not a finite list of low-dimensional specializations.

Opaque `abstract` interfaces expose comparison equations for large constructed finite witnesses. Downstream proofs use these equations rather than unfold entire records. The raw transport quotient separates coherent topological descent from finite transporter counting; the generic rational layer separates inverse existence from fraction representation. These choices favor explicit propositional equalities over unrestricted definitional computation.

The theorem’s formal scope is the same-universe, adjacent-dimension family stated in Theorem 1. Some geometric transfers and cardinality invariance lemmas allow distinct universes, but separate-universe Fubini and arbitrary finite ∞-groupoid fibers are not exported here. The alternating-product notation is a mathematical interpretation obtained by iterating the recursive loop calculation, not a separately formalized all-dimensional product-of-homotopy-group-orders endpoint; explicit comparisons with the older invariants are formalized in dimensions one and two. Nor does the artifact construct gauge field spaces, boundary restriction maps, or TQFT push–pull and gluing operators. These are distinctions of scope, not additional hypotheses hidden in the theorem.

## 8. Numerical examples

The following examples use the earlier groupoid and 2-type finite witnesses. The equivalences in `GenericGeometryBridges` and the witness-independent equalities in `GenericLowDimensional` identify their numerical masses with the generic invariant. Thus they illustrate the \(n=2\) specialization without asserting that their original proof terms reduce definitionally as generic `hcardN` expressions.

### 8.1. A higher Eilenberg–Mac Lane example

For the Cubical Eilenberg–Mac Lane type \(K_2=EM\,C_2\,2\), an independently proved \(\mathsf{Bool}\simeq\Omega^2K_2\) equivalence gives mass two. The path family has groupoid fiber mass one half and contractible total mass one; the constant Boolean family gives a disconnected total of mass four:

\[
1=\tfrac12\cdot2,\qquad 4=2\cdot2.
\tag{25}
\]

A separate loop-lift regression has mass one half. For the stored *older* finite witness, the direct endpoint is:

```agda
K₂-base-mass-by-refl : hcard2 K₂-finite ≡ two
K₂-base-mass-by-refl = refl
```

Here `two` is `[ pos 2 / (1+ 0) ]`. This is a witness-specific definitional equation for `hcard2`, not a definitional equation for the generic recursive invariant. Its numerical value transfers through `hcardN2-hcard2-any`.

### 8.2. Tautological finite families and monodromy

Use the library type \(B=\mathsf{FinSetOfCard}(\ell_0,2)\), modeling \(\mathsf{BAut}(\mathsf{Fin}\,2)\), and the tautological family \(P(X)=\mathsf{Lift}(\mathsf{carrier}(X))\). The lift places fibers in the base’s universe. Connectedness and univalence identify base loops with permutations, giving base mass one half and fiber mass two. The total has finite data and mass

\[
\operatorname{hcard}_2\!\left(\sum_{X:B}P(X)\right)
 =2\cdot\tfrac12=1.
\tag{26}
\]

The loop induced by Boolean negation swaps two distinct fiber components under the inverse-oriented action. The endpoints `total2-mass-one-for` and `swap-component-action-nontrivial` certify the equation for arbitrary total witnesses and the nontrivial action, respectively. This is a genuinely nonconstant family, not a constant Boolean substitute. The same finite-BAut interface gives a three-element tautological total with mass \(3\cdot(1/6)=1/2\). This is a fiber-cardinality-three specialization, not a dimension-three regression or a full permutation-action classification. Stored base and fiber equations have direct reflexivity proofs; constructed total equations are propositional.

### 8.3. Disconnected and empty bases

For the discrete Boolean base with \(P(\mathsf{false})=\mathsf{Unit}\) and \(P(\mathsf{true})=\mathsf{Bool}\), both component weights are one. The theorem gives

\[
\operatorname{hcard}_2\!\left(\sum_{b:\mathsf{Bool}}P(b)\right)
 =1\cdot1+2\cdot1=3.
\tag{27}
\]

A selected-fiber product would instead give \(1\cdot2=2\). The endpoints `heterogeneous-total-mass-three-for` and `heterogeneous-total-mass-three` prove the weighted result. For \(B=\bot\) and the vacuous family, the endpoints `empty-total-mass-zero-for` and `empty-total-mass-zero` give total mass zero and the empty component sum.

### 8.4. Higher homotopy and component monodromy together

Take

\[
B=\mathsf{BAut}(\mathsf{Fin}\,2)\times\mathsf{Lift}\,K_2,
\qquad P(X,k)=\mathsf{Lift}(\mathsf{carrier}(X)).
\tag{28}
\]

The family is constant in the \(K_2\) coordinate but has genuine monodromy along the BAut factor. Applying the older theorem to the reversed product with constant BAut groupoid fibers, then transferring along product swap, constructs base finiteness and proves base mass \((1/2)\cdot2=1\). Applying it to (28) constructs total finiteness and proves

\[
\operatorname{hcard}_2\!\left(\sum_{(X,k):B}P(X,k)\right)
 =2\cdot1=2.
\tag{29}
\]

The endpoint `mixed-total-mass-two-for` holds for every supplied total witness. The loop `(swap-loop,refl)` swaps two distinct fiber components under both monodromy conventions. Independently, inclusion and projection of the \(K_2\) factor give a retraction on second-loop spaces preserving two distinct second-loop classes; projection to the first factor certifies a nonidentity first-loop class. Nontrivial \(\pi_1\), \(\pi_2\), and component monodromy therefore coexist and are not inferred from the rational mass. The example does not assert a nontrivial action in the \(K_2\) coordinate, exact homotopy-group classifications, or a definitional mixed-mass equation.

### 8.5. Regressions at every dimension

`GenericChecks` applies `general-dependent-sum-theorem k` to the heterogeneous Boolean family of §8.3 for every natural stage \(k\). It proves that both the componentwise right-hand side and the constructed total have mass three, and extends the total equation to arbitrary supplied finite witnesses. The empty-base family similarly has mass zero at every stage. The explicit endpoints `heterogeneous-T3-mass-three` and `empty-T3-mass-zero` instantiate these proofs at \(k=2\), hence \(T(3)\). Their spaces remain discrete; these are higher-index applications of the closed theorem, not examples with nontrivial third homotopy. The unit and Boolean masses are also one and two at every dimension.

## Acknowledgment

Manus AI assisted with drafting, reference and source analysis, Agda development and debugging, and exposition revision.

## Appendix A. Proof artifact and reproduction

### A.1. Source map

The general-dimensional sources are in `general-n/src/`; the portable package places them in `src/`. Local proof modules use `--cubical --safe`. `GenericFinite` defines geometric finiteness. `GenericRational`, `GenericPositiveSum`, and `GenericCardinality` construct certified inversion, finite-sum positivity, and the terminating invariant. `GenericGeometryBridges` and `GenericLowDimensional` compare the earlier predicates and invariants, while `GenericDimensionStability` and `GenericChecks` supply bound stability and numerical regressions.

`GenericFubiniInterface` states the stage interfaces, and `GenericFubiniSeed` proves the seed. `GenericMonodromy` and `ComponentOrbits` construct the representative-free total-component equivalence. `GenericLoopGeometry`, `GenericLiftMass`, `GenericLoopWeights`, `GenericSupportSum`, and `GenericUnitArithmetic` provide the successor calculation assembled by `GenericConnectedStep`.

`GenericGeometryComponents` and `GenericComponentsCardinality` handle component geometry and mass. `GenericGeometryIndexed` and `GenericIndexedCardinality` prove independent finite-indexed closure and additivity. `GenericDisconnected` assembles the arbitrary-base result, and `GeneralFubini` closes the natural-number induction and exports the arbitrary-total-witness formula.

The final inventory contains 23 new modules and 136 byte-identical copied dependencies, comprising 134 earlier curated modules and two reproduction umbrellas. No copied reviewed source was modified. Inventory and selected check roots are distinguished in the source map and verification records.

### A.2. Toolchain and check status

We pin Agda 2.6.4.3 and Cubical 0.7 at commit `d69d74c8da03c70325718f96d578d51b622e1dbf` to preserve the verified dependency interfaces and witness-specific computation results; compatibility with newer releases has not been tested.

**General-dimensional reproduction, 27 November 2026.** A fresh source/cache-isolated replay of `GeneralFubini`, `GenericLowDimensional`, and `ColdMixedReproduction` completed with exit status zero. It covered the closed general theorem, numerical compatibility, and the fifteen retained theorem/support/regression roots. A second fresh replay of `GenericChecks`, importing the dimension-stability proofs and the closed theorem, also completed with exit status zero. Both started with no copied interface files, an isolated HOME, disabled library resolution, and `--cubical --safe --no-libraries --ignore-interfaces`. Exact commands, source hashes, full logs and results are retained under `general-n/reproduction/` and in the portable package’s `verification/cold-runs/`; final verification compares their loaded sources with the packaged sources.

The earlier level-two release was reproduced on 10 November 2026; its selected roots were rechecked in the first run above. Historical isolation and build notes are retained in the package’s `verification/previous/`. The package includes exact Cubical sources and a portable `REPLAY.py` helper accepting an independently installed Agda 2.6.4.3 executable. These are source/cache-isolated checks, not claims of a pristine operating-system image or hermetic compiler bootstrap.

The checks retain nonfatal `UnsupportedIndexedMatch` warnings in finite-index helpers and Cubical, and the older redundant-import `ModuleDoesntExport` warning in `RecursiveWeightBridge`. The transport-computation warning is why the paper distinguishes proved rational equalities from witness-specific reflexivity endpoints. No warning-free or general transport-normalization claim is made.

### A.3. Archival status

The companion artifact *Intrinsic Homotopy Cardinality and Higher Fubini in Cubical Agda — proof artifact* has a local archival-documentation refresh dated 28 November 2026, prepared for association with the [private repository](https://github.com/Nokidme/higher-fubini) and the [new unpublished Zenodo draft](https://zenodo.org/uploads/24619560). The new draft has reserved DOI `10.5281/zenodo.24619560`; this identifier is reserved, not registered or publicly available. The draft is configured as Software with Restricted files; creator credits and licenses remain unset. Preparation of this package does not establish that its files have been uploaded, committed, pushed, or published.

This refresh changes archival documentation only. The scientific text outside this section, Agda excerpts, all 159 local Agda sources, Cubical dependency sources, and the recorded 27 November 2026 verification evidence are unchanged; Agda was not rerun for this refresh. `DOCUMENTATION-REFRESH.json` distinguishes current manuscript and bibliography hashes from the original hashes retained in historical verification records.

The earlier draft `24138859` and its reserved DOI `10.5281/zenodo.24138859` are historical archival references retained in the original documents and evidence. That draft is inaccessible from the current logged-in account; no deletion or current-payload claim is made. Reproduction status, draft preparation, and public archival availability remain separate claims.

## References

1. Andrés Ortiz-Muñoz. *Homotopy Cardinality and Entropy*. arXiv:2501.10672, first posted 2025; version 4, 13 March 2026. [Version cited](https://arxiv.org/abs/2501.10672v4). DOI: [10.48550/arXiv.2501.10672](https://doi.org/10.48550/arXiv.2501.10672).

2. Egbert Rijke, Elisabeth Stenholm, Jonathan Prieto-Cubides, Fredrik Bakke, and contributors. *The agda-unimath library*. Software snapshot, 2026, commit `75518656f287c203b41cb7f71df46e02b987a084`, dated 18 October 2026 UTC; inspected 11 November 2026. [Source revision](https://github.com/UniMath/agda-unimath/tree/75518656f287c203b41cb7f71df46e02b987a084).

3. Mathieu Anel. *The category of π-finite spaces*. arXiv:2107.02082, first posted 2021; version 4, 3 March 2025. [Version cited](https://arxiv.org/abs/2107.02082v4). DOI: [10.48550/arXiv.2107.02082](https://doi.org/10.48550/arXiv.2107.02082).

4. The Agda Community. *Cubical Agda Library*. Version 0.7, 12 February 2024, commit `d69d74c8da03c70325718f96d578d51b622e1dbf`. Includes the modules `Cubical.Data.FinSet.Cardinality` and `Cubical.Data.FinSet.FiniteChoice`. [Source revision](https://github.com/agda/cubical/tree/d69d74c8da03c70325718f96d578d51b622e1dbf).

5. Michael Hedberg. A coherence theorem for Martin-Löf’s type theory. *Journal of Functional Programming* **8**(4), 413–436, 1998. DOI: [10.1017/S0956796898003153](https://doi.org/10.1017/S0956796898003153).

6. John C. Baez and James Dolan. From Finite Sets to Feynman Diagrams. In Björn Engquist and Wilfried Schmid, editors, *Mathematics Unlimited — 2001 and Beyond*, pp. 29–50. Springer, Berlin, Heidelberg, 2001. DOI: [10.1007/978-3-642-56478-9_3](https://doi.org/10.1007/978-3-642-56478-9_3).

7. Imma Gálvez-Carrillo, Joachim Kock, and Andrew Tonks. Homotopy linear algebra. *Proceedings of the Royal Society of Edinburgh: Section A Mathematics* **148**(2), 293–325, 2018. DOI: [10.1017/S0308210517000208](https://doi.org/10.1017/S0308210517000208).

8. Robbert Dijkgraaf and Edward Witten. Topological gauge theories and group cohomology. *Communications in Mathematical Physics* **129**(2), 393–429, 1990. DOI: [10.1007/BF02096988](https://doi.org/10.1007/BF02096988).

9. João Faria Martins and Timothy Porter. On Yetter’s Invariant and an Extension of the Dijkgraaf-Witten Invariant to Categorical Groups. *Theory and Applications of Categories* **18**, no. 4, 118–150, 2007. [Official journal record](https://www.tac.mta.ca/tac/volumes/18/4/18-04abs.html). Theorem 1.21, equation 8, in the inspected [preprint version 2](https://arxiv.org/abs/math/0608484v2), 21 December 2006, gives the mapping-space 2-type weight formula; Section 2 treats twisting separately.

10. Frank Quinn. Lectures on axiomatic topological quantum field theory. In Daniel S. Freed and Karen K. Uhlenbeck, editors, *Geometry and Quantum Field Theory*, *IAS/Park City Mathematics Series*, vol. 1, pp. 323–453. American Mathematical Society, Providence, RI, 1995. DOI: [10.1090/pcms/001/05](https://doi.org/10.1090/pcms/001/05).

11. João Faria Martins and Timothy Porter. *A categorification of Quinn’s finite total homotopy TQFT with application to TQFTs and once-extended TQFTs derived from strict omega-groupoids*. arXiv:2301.02491, first posted 2023; version 2, 29 May 2025. [Version cited](https://arxiv.org/abs/2301.02491v2). DOI: [10.48550/arXiv.2301.02491](https://doi.org/10.48550/arXiv.2301.02491). Definition 13, Lemma 47, §1.3, and §3.7.3 give the accessible primary reconstruction of Quinn’s finite-total-homotopy construction and finite-CW mapping-space finiteness.

12. Hisham Sati and Urs Schreiber. *A Global Model Structure for \(\mathbb K\)-Linear ∞-Local Systems*. arXiv:2604.05671, version 1, 7 April 2026. [Version cited](https://arxiv.org/abs/2604.05671v1). DOI: [10.48550/arXiv.2604.05671](https://doi.org/10.48550/arXiv.2604.05671).

13. Hisham Sati and Urs Schreiber. Complete Topological Quantization of Higher Gauge Fields. *SciPost Physics Lecture Notes* **127**, 2026. DOI: [10.21468/SciPostPhysLectNotes.127](https://doi.org/10.21468/SciPostPhysLectNotes.127). Inspected [preprint version 2](https://arxiv.org/abs/2512.12431v2), 8 April 2026; first posted 2025.

[1]: https://arxiv.org/abs/2501.10672v4 "Andrés Ortiz-Muñoz, Homotopy Cardinality and Entropy, arXiv version 4, 2026"
[2]: https://github.com/UniMath/agda-unimath/tree/75518656f287c203b41cb7f71df46e02b987a084 "Rijke, Stenholm, Prieto-Cubides, Bakke and contributors, The agda-unimath library, 2026 snapshot"
[3]: https://arxiv.org/abs/2107.02082v4 "Mathieu Anel, The category of pi-finite spaces, arXiv version 4, 2025"
[4]: https://github.com/agda/cubical/tree/d69d74c8da03c70325718f96d578d51b622e1dbf "The Agda Community, Cubical Agda Library, version 0.7, 2024"
[5]: https://doi.org/10.1017/S0956796898003153 "Michael Hedberg, A coherence theorem for Martin-Löf’s type theory, Journal of Functional Programming 8 issue 4, 413–436, 1998"
[6]: https://doi.org/10.1007/978-3-642-56478-9_3 "John C. Baez and James Dolan, From Finite Sets to Feynman Diagrams, Mathematics Unlimited, 29–50, 2001"
[7]: https://doi.org/10.1017/S0308210517000208 "Gálvez-Carrillo, Kock and Tonks, Homotopy linear algebra, Proceedings of the Royal Society of Edinburgh Section A 148 issue 2, 293–325, 2018"
[8]: https://doi.org/10.1007/BF02096988 "Dijkgraaf and Witten, Topological gauge theories and group cohomology, 1990"
[9]: https://www.tac.mta.ca/tac/volumes/18/4/18-04abs.html "Faria Martins and Porter, categorical-group invariant, 2007; inspected preprint math/0608484v2"
[10]: https://doi.org/10.1090/pcms/001/05 "Quinn, Lectures on axiomatic topological quantum field theory, AMS, 323–453, 1995"
[11]: https://arxiv.org/abs/2301.02491v2 "Faria Martins and Porter, reconstruction and categorification of Quinn's finite total homotopy TQFT, version 2, 2025"
[12]: https://arxiv.org/abs/2604.05671v1 "Sati and Schreiber, A Global Model Structure for K-Linear infinity-Local Systems, version 1, 2026"
[13]: https://doi.org/10.21468/SciPostPhysLectNotes.127 "Sati and Schreiber, Complete Topological Quantization of Higher Gauge Fields, SciPost Physics Lecture Notes 127, 2026"
