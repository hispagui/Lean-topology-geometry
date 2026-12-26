/-
Copyright (c) 2026 Loris De Vos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loris De Vos
-/
module

public import AlgebTop.CoveringSpaces
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Towards the Galois correspondence for covering spaces

Let `X` be a topological space and `x : X`. The file `AlgebTop.CoveringSpaces` defines the fibre
functor `fiberAction X x : CoveringSpace X ⥤ Action (Type u) (FundamentalGroup X x)`.
Here we prove the parts of the Galois correspondence that need no universal cover:

* `TopCat.CoveringSpace.smul_eq_self_of_mem_range`, `mem_range_of_smul_eq_self`: the stabiliser
  of `e` in the fibre is the image of `p_* : π₁(E, e) → π₁(X, x)`.
* `TopCat.CoveringSpace.isPretransitive`: if `E` is path-connected, `π₁(X, x)` acts transitively on
  every fibre.
* `TopCat.CoveringSpace.exists_fiberMap_eq`: if `E` is path-connected and locally path-connected,
  every `π₁(X, x)`-equivariant map of fibres `E_x → E'_x` comes from a unique morphism of covering
  spaces `E ⟶ E'`. This is the lifting criterion (Hatcher, Prop. 1.33) in disguise.
* `TopCat.ConnectedCoveringSpace X`: path-connected, locally path-connected covering spaces.
* The fibre functor restricted to `ConnectedCoveringSpace X` is fully faithful when `X` is
  path-connected (`full_fiberAction`, together with `faithful_fiberAction`).
* `TopCat.CoveringSpace.Deck E`: the deck group `Aut E`, acting on `E` and on each fibre,
  commuting with monodromy.
* `TopCat.GaloisCoveringSpace X`: connected coverings whose deck group is transitive on fibres.
* `TopCat.GaloisCoveringSpace.isGalois_iff_range_normal` (step 1): over a path-connected base, a
  connected covering is Galois iff `p_* π₁(E, e₀)` is normal in `π₁(X, x)`.
* `TopCat.GaloisCoveringSpace.quotientRangeEquivDeck` (step 2): for a Galois covering,
  `π₁(X, x) ⧸ p_* π₁(E, e₀) ≃* Deck E`, induced by `γ ↦ (the deck map sending e₀ to γ⁻¹ • e₀)`.

## What is missing for the full correspondence

The remaining statement is essential surjectivity: when `X` is connected, locally path-connected
and semilocally simply connected, every transitive `π₁(X, x)`-set is the fibre of a connected
covering space (equivalently, every subgroup `H ≤ π₁(X, x)` is `p_* π₁(E, e)` for some connected
covering). This needs the construction of the universal cover. Mathlib (December 2026) does not
yet have a definition of semilocally simply connected spaces or of the universal cover, so this
file stops there.

We also assume `LocallyPathConnectedSpace E.total` rather than deducing it from
`LocallyPathConnectedSpace X`: Mathlib does not yet have the lemma that a space which is locally
homeomorphic to a locally path-connected space is locally path-connected.
-/

universe u

noncomputable section

@[expose] public section

open CategoryTheory Topology

namespace TopCat

namespace CoveringSpace

variable {X : TopCat.{u}}

/-! ### Stabilisers of points in the fibre -/

/-- A loop at `p e` that is the image of a loop at `e` fixes `e`. -/
theorem smul_eq_self_of_mem_range (E : CoveringSpace X) (e : E.total)
    {γ : FundamentalGroup X (E.proj e)}
    (hγ : γ ∈ (FundamentalGroup.map ⟨E.proj, E.isCoveringMap_proj.continuous⟩ e).range) :
    γ • (⟨e, rfl⟩ : E.fiber (E.proj e)) = ⟨e, rfl⟩ := by
  obtain ⟨δ, rfl⟩ := hγ
  rw [smul_def]
  apply E.isCoveringMap_proj.monodromy_eq_of_map_eq δ.asHom
  simp only [FundamentalGroup.map_apply_asHom]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-- A loop at `x` that fixes a point `e` of the fibre over `x` is the image of a loop at `e`:
lift it starting at `e`; the lift ends at `e`, so it is a loop. -/
theorem mem_range_of_smul_eq_self (E : CoveringSpace X) {x : X} (e : E.fiber x)
    {γ : FundamentalGroup X x} (h : γ • e = e) :
    γ ∈ (FundamentalGroup.mapOfEq ⟨E.proj, E.isCoveringMap_proj.continuous⟩
      (show E.proj e.val = x from e.property)).range := by
  let Γ := E.isCoveringMap_proj.liftPathQuotient γ.asHom e
  refine ⟨.of (Γ.cast rfl (congrArg Subtype.val h).symm), ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  ext1
  simp only [Path.Homotopic.Quotient.map_cast, Γ,
    IsCoveringMap.map_liftPathQuotient]
  apply eq_of_heq
  iterate 3 refine (Path.Homotopic.Quotient.cast_heq _ _).trans ?_
  rfl

/-! ### Transitivity of the monodromy action -/

/-- If the total space is path-connected, `π₁(X, x)` acts transitively on the fibre over `x`. -/
instance isPretransitive (E : CoveringSpace X) [PathConnectedSpace E.total] (x : X) :
    MulAction.IsPretransitive (FundamentalGroup X x) (E.fiber x) where
  exists_smul_eq e e' := by
    let Γ : Path.Homotopic.Quotient e.val e'.val := .mk (PathConnectedSpace.somePath _ _)
    refine ⟨.of ((Γ.map ⟨E.proj, E.isCoveringMap_proj.continuous⟩).cast
      e.property.symm e'.property.symm), ?_⟩
    rw [smul_def]
    apply E.isCoveringMap_proj.monodromy_eq_of_map_eq Γ
    simp only
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-! ### Equivariant maps of fibres come from morphisms of covering spaces -/

/-- **Fullness of the fibre functor.** If `E` is path-connected and locally path-connected and
its fibre over `x` is nonempty, every `π₁(X, x)`-equivariant map from the fibre of `E` to the
fibre of `E'` over `x` is induced by a morphism of covering spaces `E ⟶ E'`. -/
theorem exists_fiberMap_eq {E E' : CoveringSpace X} [PathConnectedSpace E.total]
    [LocallyPathConnectedSpace E.total] {x : X} [Nonempty (E.fiber x)]
    (φ : E.fiber x → E'.fiber x) (hφ : ∀ (γ : FundamentalGroup X x) e, φ (γ • e) = γ • φ e) :
    ∃ f : E ⟶ E', fiberMap f x = φ := by
  obtain ⟨⟨a, ha⟩⟩ := ‹Nonempty (E.fiber x)›
  have ha : E.proj a = x := ha
  subst ha
  set e₀ : E.fiber (E.proj a) := ⟨a, rfl⟩
  -- lift `p : E → X` through `p' : E' → X`, sending `a` to `φ e₀`
  have le : (FundamentalGroup.map ⟨E.proj, E.isCoveringMap_proj.continuous⟩ a).range ≤
      (FundamentalGroup.mapOfEq ⟨E'.proj, E'.isCoveringMap_proj.continuous⟩
        (show E'.proj (φ e₀).val = E.proj a from (φ e₀).property)).range := by
    rintro γ hγ
    apply mem_range_of_smul_eq_self
    rw [← hφ, smul_eq_self_of_mem_range E a hγ]
  obtain ⟨F, ⟨hFa, hF⟩, -⟩ :=
    E'.isCoveringMap_proj.existsUnique_continuousMap_lifts_of_range_le (A := E.total)
      (f := ⟨E.proj, E.isCoveringMap_proj.continuous⟩) (a₀ := a) (e₀ := (φ e₀).val) (φ e₀).property le
  let f : E ⟶ E' := ObjectProperty.homMk (Over.homMk (TopCat.ofHom F) (by
    ext t
    exact congr_fun hF t))
  have hf₀ : fiberMap f _ e₀ = φ e₀ := Subtype.ext hFa
  refine ⟨f, funext fun e ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := MulAction.exists_smul_eq (FundamentalGroup X (E.proj a)) e₀ e
  rw [fiberMap_smul, hf₀, hφ]

/-- Morphisms out of a path-connected covering space are determined by their value at a single
point (uniqueness of lifts). -/
theorem hom_ext_of_apply_eq {E E' : CoveringSpace X} [PathConnectedSpace E.total]
    {f g : E ⟶ E'} (e : E.total) (h : f.hom.left e = g.hom.left e) : f = g := by
  ext t
  have := E'.isCoveringMap_proj.eq_of_comp_eq (A := E.total) f.hom.left.hom.continuous
    g.hom.left.hom.continuous (by ext t; simp) e h
  exact congr_fun this t

/-! ### Deck transformations -/

/-- The group of deck transformations of a covering space: its automorphisms over `X`. -/
abbrev Deck (E : CoveringSpace X) : Type u := Aut E

instance (E : CoveringSpace X) : MulAction E.Deck E.total where
  smul h e := h.asIso.hom.hom.left e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma Deck.smul_def {E : CoveringSpace X} (h : E.Deck) (e : E.total) :
    h • e = h.asIso.hom.hom.left e := rfl

@[simp]
lemma Deck.proj_smul {E : CoveringSpace X} (h : E.Deck) (e : E.total) :
    E.proj (h • e) = E.proj e :=
  proj_hom_left_apply h.asIso.hom e

/-- Deck transformations of a path-connected covering that agree at a point are equal. -/
theorem Deck.eq_of_smul_eq {E : CoveringSpace X} [PathConnectedSpace E.total]
    {h k : E.Deck} (e : E.total) (H : h • e = k • e) : h = k :=
  Aut.ext (Iso.ext (hom_ext_of_apply_eq e H))

/-- The deck group acts on each fibre. -/
instance (E : CoveringSpace X) (x : X) : MulAction E.Deck (E.fiber x) where
  smul h e := fiberMap h.asIso.hom x e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
lemma Deck.coe_smul_fiber {E : CoveringSpace X} {x : X} (h : E.Deck) (e : E.fiber x) :
    ((h • e : E.fiber x) : E.total) = h • (e : E.total) := rfl

/-- The deck action commutes with monodromy. -/
instance (E : CoveringSpace X) (x : X) :
    SMulCommClass E.Deck (FundamentalGroup X x) (E.fiber x) where
  smul_comm h γ e := fiberMap_smul h.asIso.hom γ e

instance (E : CoveringSpace X) (x : X) :
    SMulCommClass (FundamentalGroup X x) E.Deck (E.fiber x) :=
  SMulCommClass.symm _ _ _

/-- Deck transformations commute with monodromy along any path. -/
lemma Deck.smul_monodromy {E : CoveringSpace X} (h : E.Deck) {x y : X}
    (γ : Path.Homotopic.Quotient x y) (e : E.fiber x) :
    h • E.monodromy γ e = E.monodromy γ (h • e) :=
  map_monodromy h.asIso.hom γ e

/-! ### Stabilisers and endomorphisms -/

/-- The image of `p_* : π₁(E, e) → π₁(X, x)` is the stabiliser of `e` for the monodromy
action. -/
theorem range_mapOfEq_eq_stabilizer (E : CoveringSpace X) {x : X} (e : E.fiber x) :
    (FundamentalGroup.mapOfEq ⟨E.proj, E.isCoveringMap_proj.continuous⟩
      (show E.proj e.val = x from e.property)).range =
      MulAction.stabilizer (FundamentalGroup X x) e := by
  ext γ
  refine ⟨?_, mem_range_of_smul_eq_self E e⟩
  rintro ⟨δ, rfl⟩
  rw [MulAction.mem_stabilizer_iff, smul_def]
  apply E.isCoveringMap_proj.monodromy_eq_of_map_eq δ.asHom
  rw [FundamentalGroup.mapOfEq_apply]
  apply eq_of_heq
  refine HEq.trans ?_ (Path.Homotopic.Quotient.cast_heq _ _).symm
  refine HEq.trans ?_ (Path.Homotopic.Quotient.cast_heq _ _).symm
  rfl

/-- If the stabiliser of `e` is contained in the stabiliser of `e'`, then elements of `π₁` that
agree on `e` agree on `e'`. -/
lemma smul_eq_smul_of_stabilizer_le (E : CoveringSpace X) {x : X} {e e' : E.fiber x}
    (hle : MulAction.stabilizer (FundamentalGroup X x) e ≤
      MulAction.stabilizer (FundamentalGroup X x) e')
    {γ γ' : FundamentalGroup X x} (h : γ • e = γ' • e) : γ • e' = γ' • e' := by
  have : γ⁻¹ * γ' ∈ MulAction.stabilizer (FundamentalGroup X x) e := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
  have := hle this
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at this
  exact this.symm

/-- If `E` is path-connected and locally path-connected and the stabiliser of `e` is contained in
the stabiliser of `e'` (two points of the same fibre), there is an endomorphism of `E` sending
`e` to `e'`. -/
theorem exists_endo_of_stabilizer_le {E : CoveringSpace X} [PathConnectedSpace E.total]
    [LocallyPathConnectedSpace E.total] {x : X} {e e' : E.fiber x}
    (hle : MulAction.stabilizer (FundamentalGroup X x) e ≤
      MulAction.stabilizer (FundamentalGroup X x) e') :
    ∃ f : E ⟶ E, fiberMap f x e = e' := by
  have : Nonempty (E.fiber x) := ⟨e⟩
  choose g hg using MulAction.exists_smul_eq (FundamentalGroup X x) e
  obtain ⟨f, hf⟩ := exists_fiberMap_eq (E := E) (E' := E) (fun z ↦ g z • e') fun δ z ↦ by
    rw [smul_smul]
    apply smul_eq_smul_of_stabilizer_le E hle
    rw [hg, mul_smul, hg]
  refine ⟨f, ?_⟩
  rw [hf]
  apply (smul_eq_smul_of_stabilizer_le E hle (γ' := 1) (by rw [hg, one_smul])).trans (one_smul _ _)

/-- If two points of a fibre of a path-connected, locally path-connected covering space have the
same stabiliser, some deck transformation sends one to the other. -/
theorem exists_deck_of_stabilizer_eq {E : CoveringSpace X} [PathConnectedSpace E.total]
    [LocallyPathConnectedSpace E.total] {x : X} {e e' : E.fiber x}
    (heq : MulAction.stabilizer (FundamentalGroup X x) e =
      MulAction.stabilizer (FundamentalGroup X x) e') :
    ∃ h : E.Deck, h • e = e' := by
  obtain ⟨f, hf⟩ := exists_endo_of_stabilizer_le heq.le
  obtain ⟨g, hg⟩ := exists_endo_of_stabilizer_le heq.ge
  have hfg : f ≫ g = 𝟙 E := hom_ext_of_apply_eq e.val <| by
    simpa using congr_arg Subtype.val ((congr_arg (fiberMap g x) hf).trans hg)
  have hgf : g ≫ f = 𝟙 E := hom_ext_of_apply_eq e'.val <| by
    simpa using congr_arg Subtype.val ((congr_arg (fiberMap f x) hg).trans hf)
  exact ⟨Aut.of ⟨f, g, hfg, hgf⟩, hf⟩

end CoveringSpace

/-! ### Connected covering spaces -/

variable (X : TopCat.{u})

/-- The property of a covering space that its total space is path-connected and locally
path-connected. -/
def CoveringSpace.isConnected : ObjectProperty (CoveringSpace X) :=
  fun E ↦ PathConnectedSpace E.total ∧ LocallyPathConnectedSpace E.total

/-- The category of path-connected, locally path-connected covering spaces of `X`. -/
abbrev ConnectedCoveringSpace : Type (u + 1) := (CoveringSpace.isConnected X).FullSubcategory

namespace ConnectedCoveringSpace

variable {X}

instance (E : ConnectedCoveringSpace X) : PathConnectedSpace E.obj.total := E.property.1
instance (E : ConnectedCoveringSpace X) : LocallyPathConnectedSpace E.obj.total := E.property.2

/-- Over a path-connected base, the fibres of a nonempty covering space are nonempty: transport
any point to the fibre over `x` along a path. -/
instance nonempty_fiber [PathConnectedSpace X] (E : ConnectedCoveringSpace X) (x : X) :
    Nonempty (E.obj.fiber x) :=
  let e : E.obj.total := Classical.arbitrary _
  ⟨E.obj.monodromy (.mk (PathConnectedSpace.somePath (E.obj.proj e) x)) ⟨e, rfl⟩⟩

variable (X) in
/-- The fibre functor on connected covering spaces, to `π₁(X, x)`-sets. -/
abbrev fiberAction (x : X) : ConnectedCoveringSpace X ⥤ Action (Type u) (FundamentalGroup X x) :=
  (CoveringSpace.isConnected X).ι ⋙ CoveringSpace.fiberAction X x

/-- On connected covering spaces of a path-connected space, the fibre functor is full. -/
instance full_fiberAction [PathConnectedSpace X] (x : X) : (fiberAction X x).Full where
  map_surjective {E E'} φ := by
    let ψ : E.obj.fiber x → E'.obj.fiber x := fun e ↦ φ.hom e
    have hψ (γ : FundamentalGroup X x) (e : E.obj.fiber x) : ψ (γ • e) = γ • ψ e :=
      ConcreteCategory.congr_hom (φ.comm γ) e
    obtain ⟨f, hf⟩ := CoveringSpace.exists_fiberMap_eq ψ hψ
    refine ⟨ObjectProperty.homMk f, ?_⟩
    ext e
    exact congr_fun hf e

/-- On connected covering spaces of a path-connected space, the fibre functor is faithful. -/
instance faithful_fiberAction [PathConnectedSpace X] (x : X) : (fiberAction X x).Faithful :=
  inferInstance

/-- **Galois correspondence, fully faithful part.** For a path-connected space `X`, the fibre
functor identifies morphisms of connected covering spaces with `π₁(X, x)`-equivariant maps of
fibres. -/
def fullyFaithfulFiberAction [PathConnectedSpace X] (x : X) : (fiberAction X x).FullyFaithful :=
  .ofFullyFaithful _

end ConnectedCoveringSpace

/-! ### Galois covering spaces -/

/-- A connected covering space is Galois if its deck group acts transitively on every fibre. -/
def CoveringSpace.isGalois : ObjectProperty (CoveringSpace X) :=
  fun E ↦ CoveringSpace.isConnected X E ∧
    ∀ e e' : E.total, E.proj e = E.proj e' → ∃ h : E.Deck, h • e = e'

/-- The category of Galois covering spaces of `X`. -/
abbrev GaloisCoveringSpace : Type (u + 1) := (CoveringSpace.isGalois X).FullSubcategory

namespace GaloisCoveringSpace

open CoveringSpace MulAction

variable {X}

instance (E : GaloisCoveringSpace X) : PathConnectedSpace E.obj.total := E.property.1.1
instance (E : GaloisCoveringSpace X) : LocallyPathConnectedSpace E.obj.total := E.property.1.2

/-- A Galois covering space, seen as a connected covering space. -/
def toConnected (E : GaloisCoveringSpace X) : ConnectedCoveringSpace X :=
  ⟨E.obj, E.property.1⟩

instance (E : GaloisCoveringSpace X) (x : X) : IsPretransitive E.obj.Deck (E.obj.fiber x) where
  exists_smul_eq e e' := by
    have he : E.obj.proj e.val = x := e.property
    have he' : E.obj.proj e'.val = x := e'.property
    obtain ⟨h, hh⟩ := E.property.2 e.val e'.val (he.trans he'.symm)
    exact ⟨h, Subtype.ext hh⟩

/-! #### Step 1: Galois iff the image of `π₁(E, e)` is normal -/

section Normal

variable [PathConnectedSpace X] (E : ConnectedCoveringSpace X) {x : X}

/-- If the deck group is transitive on one fibre, it is transitive on every fibre: transport
along a path, using that deck transformations commute with monodromy. -/
theorem isGalois_of_isPretransitive [IsPretransitive E.obj.Deck (E.obj.fiber x)] :
    isGalois X E.obj := by
  refine ⟨E.property, fun e e' he ↦ ?_⟩
  let c : Path.Homotopic.Quotient x (E.obj.proj e) := .mk (PathConnectedSpace.somePath _ _)
  obtain ⟨a, ha⟩ := (E.obj.isCoveringMap_proj.monodromy_bijective c).2 ⟨e, rfl⟩
  obtain ⟨a', ha'⟩ := (E.obj.isCoveringMap_proj.monodromy_bijective c).2 ⟨e', he.symm⟩
  obtain ⟨h, rfl⟩ := exists_smul_eq E.obj.Deck a a'
  refine ⟨h, ?_⟩
  have := Deck.smul_monodromy h c a
  rw [show E.obj.monodromy c a = _ from ha, show E.obj.monodromy c (h • a) = _ from ha'] at this
  exact congr_arg Subtype.val this

omit [PathConnectedSpace X] in
/-- For a Galois covering, all points of a fibre have the same stabiliser. -/
theorem stabilizer_eq_of_isGalois (hE : isGalois X E.obj) (e e' : E.obj.fiber x) :
    stabilizer (FundamentalGroup X x) e = stabilizer (FundamentalGroup X x) e' := by
  have he : E.obj.proj e.val = x := e.property
  have he' : E.obj.proj e'.val = x := e'.property
  obtain ⟨h, hh⟩ := hE.2 e.val e'.val (he.trans he'.symm)
  obtain rfl : h • e = e' := Subtype.ext hh
  exact (stabilizer_smul_eq_right h e).symm

omit [PathConnectedSpace X] in
/-- In a transitive action, a normal stabiliser is the stabiliser of every point. -/
lemma stabilizer_eq_of_normal (e₀ e : E.obj.fiber x)
    (hN : (stabilizer (FundamentalGroup X x) e₀).Normal) :
    stabilizer (FundamentalGroup X x) e = stabilizer (FundamentalGroup X x) e₀ := by
  obtain ⟨g, rfl⟩ := exists_smul_eq (FundamentalGroup X x) e₀ e
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  ext γ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  constructor
  · intro hγ
    simpa [mul_assoc] using hN.conj_mem _ hγ g
  · intro hγ
    simpa [mul_assoc] using hN.conj_mem _ hγ g⁻¹

/-- **Step 1.** A connected covering space of a path-connected space is Galois if and only if the
stabiliser of a point `e₀` of the fibre over `x` is a normal subgroup of `π₁(X, x)`. -/
theorem isGalois_iff_stabilizer_normal (e₀ : E.obj.fiber x) :
    isGalois X E.obj ↔ (stabilizer (FundamentalGroup X x) e₀).Normal := by
  constructor
  · intro hE
    refine ⟨fun γ hγ δ ↦ ?_⟩
    rw [← stabilizer_eq_of_isGalois E hE (δ • e₀) e₀, stabilizer_smul_eq_stabilizer_map_conj]
    exact ⟨γ, hγ, rfl⟩
  · intro hN
    have : IsPretransitive E.obj.Deck (E.obj.fiber x) := ⟨fun e e' ↦
      exists_deck_of_stabilizer_eq ((stabilizer_eq_of_normal E e₀ e hN).trans
        (stabilizer_eq_of_normal E e₀ e' hN).symm)⟩
    exact isGalois_of_isPretransitive (x := x) E

/-- **Step 1**, with the image of `p_* : π₁(E, e₀) → π₁(X, x)`. -/
theorem isGalois_iff_range_normal (e₀ : E.obj.fiber x) :
    isGalois X E.obj ↔
      (FundamentalGroup.mapOfEq ⟨E.obj.proj, E.obj.isCoveringMap_proj.continuous⟩
        (show E.obj.proj e₀.val = x from e₀.property)).range.Normal := by
  rw [range_mapOfEq_eq_stabilizer, isGalois_iff_stabilizer_normal]

end Normal

/-! #### Step 2: the deck group is `π₁(X, x)` modulo the image of `π₁(E, e)` -/

section DeckEquiv

variable (E : GaloisCoveringSpace X) {x : X} (e₀ : E.obj.fiber x)

/-- The deck transformation sending `e₀` to `γ⁻¹ • e₀`. The inverse makes this a group
homomorphism: monodromy is a left action commuting with deck transformations, so without it
we would get an anti-homomorphism. -/
def toDeck : FundamentalGroup X x →* E.obj.Deck where
  toFun γ := (exists_smul_eq E.obj.Deck e₀ (γ⁻¹ • e₀)).choose
  map_one' := by
    apply Deck.eq_of_smul_eq e₀.val
    rw [← Deck.coe_smul_fiber, (exists_smul_eq E.obj.Deck e₀ _).choose_spec, inv_one, one_smul,
      one_smul]
  map_mul' γ δ := by
    apply Deck.eq_of_smul_eq e₀.val
    rw [← Deck.coe_smul_fiber, ← Deck.coe_smul_fiber, (exists_smul_eq E.obj.Deck e₀ _).choose_spec,
      mul_smul, (exists_smul_eq E.obj.Deck e₀ _).choose_spec, smul_comm,
      (exists_smul_eq E.obj.Deck e₀ _).choose_spec, mul_inv_rev, mul_smul]

lemma toDeck_smul (γ : FundamentalGroup X x) : toDeck E e₀ γ • e₀ = γ⁻¹ • e₀ :=
  (exists_smul_eq E.obj.Deck e₀ (γ⁻¹ • e₀)).choose_spec

lemma toDeck_surjective : Function.Surjective (toDeck E e₀) := fun h ↦ by
  obtain ⟨γ, hγ⟩ := exists_smul_eq (FundamentalGroup X x) e₀ (h • e₀)
  refine ⟨γ⁻¹, Deck.eq_of_smul_eq e₀.val ?_⟩
  rw [← Deck.coe_smul_fiber, ← Deck.coe_smul_fiber, toDeck_smul, inv_inv, hγ]

lemma ker_toDeck : (toDeck E e₀).ker = stabilizer (FundamentalGroup X x) e₀ := by
  ext γ
  rw [MonoidHom.mem_ker, mem_stabilizer_iff]
  constructor
  · intro h
    have := toDeck_smul E e₀ γ
    rw [h, one_smul, eq_comm, inv_smul_eq_iff] at this
    exact this.symm
  · intro h
    apply Deck.eq_of_smul_eq e₀.val
    rw [← Deck.coe_smul_fiber, toDeck_smul, one_smul]
    congr 1
    rw [inv_smul_eq_iff, h]

instance : (stabilizer (FundamentalGroup X x) e₀).Normal :=
  ker_toDeck E e₀ ▸ inferInstance

/-- **Step 2.** For a Galois covering space, the deck group is isomorphic to `π₁(X, x)` modulo
the stabiliser of a point `e₀` of the fibre. -/
noncomputable def quotientStabilizerEquivDeck :
    FundamentalGroup X x ⧸ stabilizer (FundamentalGroup X x) e₀ ≃* E.obj.Deck :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toDeck E e₀).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (toDeck_surjective E e₀))

instance : (FundamentalGroup.mapOfEq ⟨E.obj.proj, E.obj.isCoveringMap_proj.continuous⟩
    (show E.obj.proj e₀.val = x from e₀.property)).range.Normal := by
  rw [range_mapOfEq_eq_stabilizer]; infer_instance

/-- **Step 2**, with the image of `p_* : π₁(E, e₀) → π₁(X, x)`:
`Deck(E) ≃ π₁(X, x) ⧸ p_* π₁(E, e₀)`. -/
noncomputable def quotientRangeEquivDeck :
    FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq
      ⟨E.obj.proj, E.obj.isCoveringMap_proj.continuous⟩
      (show E.obj.proj e₀.val = x from e₀.property)).range ≃* E.obj.Deck :=
  (QuotientGroup.quotientMulEquivOfEq (range_mapOfEq_eq_stabilizer E.obj e₀)).trans
    (quotientStabilizerEquivDeck E e₀)

end DeckEquiv

end GaloisCoveringSpace

end TopCat

end

end
