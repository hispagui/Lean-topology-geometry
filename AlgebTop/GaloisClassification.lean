/-
Copyright (c) 2026 Loris De Vos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loris De Vos
-/
module

public import AlgebTop.GaloisCorrespondence

/-!
# The main classification of coverings (Theorem 1.2.19 of the thesis)

Let `X` be a path-connected space, `Y → X` a Galois covering and `G = Deck(Y)`.

* `GaloisCoveringSpace.quotient Y K`: for a subgroup `K ≤ G`, the covering `Y/K → X`.
  (`isCoveringMap_quotientProj`: it is a covering map.)
* `GaloisCoveringSpace.deckOver f`: for an intermediate covering `f : Y ⟶ Z`, the subgroup
  `Aut(Y|Z) ≤ G` of deck transformations `h` with `f ∘ h = f`.
* `GaloisCoveringSpace.isQuotientCoveringMap_left`: `f : Y → Z` is a quotient covering map by
  `Aut(Y|Z)`; in particular a covering on which `Aut(Y|Z)` acts transitively on fibres
  (a Galois covering).
* `GaloisCoveringSpace.quotientIso f : Y/Aut(Y|Z) ≅ Z`, compatible with the maps from `Y`.
* `GaloisCoveringSpace.deckOver_toQuotient`: `Aut(Y|(Y/K)) = K`.
* `GaloisCoveringSpace.subgroupEquivIntermediate`: the bijection between subgroups of `G` and
  intermediate connected coverings up to isomorphism under `Y`.
* `GaloisCoveringSpace.isGalois_iff_deckOver_normal`: `Z` is Galois iff `Aut(Y|Z)` is normal,
  and then `GaloisCoveringSpace.deckQuotientEquiv : G ⧸ Aut(Y|Z) ≃* Deck(Z)`.
-/

universe u

noncomputable section

@[expose] public section

open CategoryTheory Topology MulAction

namespace TopCat

namespace GaloisCoveringSpace

open CoveringSpace

variable {X : TopCat.{u}} [PathConnectedSpace X] (Y : GaloisCoveringSpace X)

/-! ### `Y → X` is a quotient covering map by its deck group -/

instance : ContinuousConstSMul Y.obj.Deck Y.obj.total :=
  ⟨fun h ↦ h.asIso.hom.hom.left.hom.continuous⟩

instance : IsCancelSMul Y.obj.Deck Y.obj.total where
  left_cancel' h e e' H := by
    simpa using congr_arg (h⁻¹ • ·) H
  right_cancel' h k e H := Deck.eq_of_smul_eq e H

omit [PathConnectedSpace X] in
lemma proj_eq_iff_mem_orbit {e₁ e₂ : Y.obj.total} :
    Y.obj.proj e₁ = Y.obj.proj e₂ ↔ e₁ ∈ orbit Y.obj.Deck e₂ := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Y.property.2 e₂ e₁ h.symm
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    exact Deck.proj_smul g e₂

lemma proj_surjective : Function.Surjective Y.obj.proj := fun x ↦
  let e : Y.toConnected.obj.fiber x :=
    (ConnectedCoveringSpace.nonempty_fiber Y.toConnected x).some
  ⟨e.val, e.property⟩

theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap Y.obj.proj Y.obj.Deck :=
  (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
    ⟨Y.obj.isCoveringMap_proj, proj_surjective Y, inferInstance, inferInstance,
      (proj_eq_iff_mem_orbit Y)⟩

/-! ### The quotient `Y/K` -/

variable (K : Subgroup Y.obj.Deck)

/-- The total space of `Y/K`. -/
abbrev QuotientSpace : Type u := Quotient (orbitRel K Y.obj.total)

/-- The quotient map `Y → Y/K`. -/
abbrev mkQ : Y.obj.total → QuotientSpace Y K := Quotient.mk _

omit [PathConnectedSpace X] in
lemma mkQ_eq_iff {a b : Y.obj.total} : mkQ Y K a = mkQ Y K b ↔ ∃ k : K, (k : Y.obj.Deck) • b = a :=
  Quotient.eq''.trans (orbitRel_apply.trans Iff.rfl)

omit [PathConnectedSpace X] in
lemma mkQ_smul (k : K) (a : Y.obj.total) : mkQ Y K ((k : Y.obj.Deck) • a) = mkQ Y K a :=
  (mkQ_eq_iff Y K).2 ⟨k, rfl⟩

instance : ContinuousConstSMul K Y.obj.total :=
  ⟨fun k ↦ continuous_const_smul (k : Y.obj.Deck)⟩

/-- The projection `Y/K → X`. -/
def quotientProj : QuotientSpace Y K → X :=
  Quotient.lift Y.obj.proj fun a b h ↦ by
    obtain ⟨k, rfl⟩ := (orbitRel_apply.1 h)
    exact Deck.proj_smul (k : Y.obj.Deck) b

omit [PathConnectedSpace X] in
@[simp] lemma quotientProj_mkQ (a : Y.obj.total) : quotientProj Y K (mkQ Y K a) = Y.obj.proj a :=
  rfl

omit [PathConnectedSpace X] in
lemma continuous_quotientProj : Continuous (quotientProj Y K) :=
  continuous_quot_lift _ Y.obj.proj.hom.continuous

omit [PathConnectedSpace X] in
lemma isOpenMap_mkQ : IsOpenMap (mkQ Y K) := isOpenMap_quotient_mk'_mul

omit [PathConnectedSpace X] in
lemma isOpenMap_quotientProj : IsOpenMap (quotientProj Y K) := fun O hO ↦ by
  have : quotientProj Y K '' O = Y.obj.proj '' (mkQ Y K ⁻¹' O) := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, rfl⟩ := Quot.mk_surjective z
      exact ⟨y, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, rfl⟩
  rw [this]
  exact Y.obj.isCoveringMap_proj.isOpenMap _ (hO.preimage continuous_quot_mk)

/-- **`Y/K → X` is a covering map.** Around a point `e` of `Y`, take an open `U` whose
`G`-translates are pairwise disjoint. The images in `Y/K` of the translates `g • U`, indexed by
the cosets `K g`, are pairwise disjoint opens which `Y/K → X` maps homeomorphically onto
`p(U)`. -/
theorem isCoveringMap_quotientProj : IsCoveringMap (quotientProj Y K) := by
  classical
  let G := Y.obj.Deck
  let ι := Quotient (QuotientGroup.rightRel K)
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hq := isQuotientCoveringMap_proj Y
  have key : ∀ x : X, ∃ t : Bundle.Trivialization ι (quotientProj Y K), x ∈ t.baseSet := by
    intro x
    obtain ⟨e, rfl⟩ := proj_surjective Y x
    obtain ⟨U₀, hU₀, hdisj₀⟩ := hq.disjoint e
    set U := interior U₀
    have hUo : IsOpen U := isOpen_interior
    have heU : e ∈ U := mem_interior_iff_mem_nhds.2 hU₀
    have hdisj : ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1 := fun g hg ↦
      hdisj₀ g (hg.mono (Set.inter_subset_inter (Set.image_mono interior_subset) interior_subset))
    -- two points of `U` in the same fibre are equal
    have hinjU : ∀ a ∈ U, ∀ b ∈ U, ∀ g : G, g • a = b → a = b := by
      intro a ha b hb g hg
      have : g = 1 := hdisj g ⟨b, ⟨a, ha, hg⟩, hb⟩
      rw [← hg, this, one_smul]
    let V : Set X := Y.obj.proj '' U
    let W : ι → Set (QuotientSpace Y K) := fun c ↦ mkQ Y K '' ((c.out • ·) '' U)
    have hWo : ∀ c, IsOpen (W c) := fun c ↦
      isOpenMap_mkQ Y K _ (isOpenMap_smul c.out U hUo)
    have hsurj : ∀ c, (W c).SurjOn (quotientProj Y K) V := by
      rintro c _ ⟨a, ha, rfl⟩
      exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, Deck.proj_smul _ _⟩
    have : Nonempty (X → QuotientSpace Y K) := ⟨fun _ ↦ mkQ Y K e⟩
    refine ⟨(Y.obj.isCoveringMap_proj.isOpenMap U hUo).trivializationDiscrete W V
      (fun c W' hW'V ↦ ⟨fun h ↦ (h.preimage (continuous_quotientProj Y K)).inter (hWo c),
        fun h ↦ ?_⟩) (fun c ↦ ?_) hsurj (fun c c' hcc' ↦ ?_) ?_, e, heU, rfl⟩
    · -- openness: `W' = q (q⁻¹ W' ∩ W c)` and `q` is open
      convert isOpenMap_quotientProj Y K _ h
      ext v
      refine ⟨fun hv ↦ ?_, fun ⟨z, ⟨hz, _⟩, hzv⟩ ↦ hzv ▸ hz⟩
      obtain ⟨z, hz, rfl⟩ := hsurj c (hW'V hv)
      exact ⟨z, ⟨hv, hz⟩, rfl⟩
    · -- injectivity on each sheet
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩ hab
      simp only [quotientProj_mkQ, Deck.proj_smul] at hab
      obtain ⟨g, hg⟩ := (proj_eq_iff_mem_orbit Y).1 hab.symm
      rw [hinjU a ha b hb g hg]
    · -- disjointness of the sheets
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, hab⟩
      obtain ⟨k, hk⟩ := (mkQ_eq_iff Y K).1 hab
      simp only at hk
      -- `c'.out • b = k • c.out • a`, so `b = (c'.out⁻¹ * k * c.out) • a`
      have h1 : (c'.out⁻¹ * (k : G) * c.out) • a = b := by
        rw [mul_smul, mul_smul, hk, inv_smul_smul]
      have h2 : c'.out⁻¹ * (k : G) * c.out = 1 := hdisj _ ⟨b, ⟨a, ha, h1⟩, hb⟩
      apply hcc'
      rw [← c.out_eq, ← c'.out_eq]
      apply Quotient.sound
      refine QuotientGroup.rightRel_apply.mpr ?_
      have h3 : (k : G) * c.out = c'.out := by
        simpa [mul_assoc] using congr_arg (c'.out * ·) h2
      rw [← h3, mul_inv_cancel_right]
      exact k.2
    · -- the sheets cover the preimage of `V`
      rintro z ⟨a, ha, hza⟩
      obtain ⟨y, rfl⟩ := Quot.mk_surjective z
      obtain ⟨g, rfl⟩ := (proj_eq_iff_mem_orbit Y).1 hza.symm
      let c : ι := Quotient.mk _ g
      -- `c.out = k * g` for some `k ∈ K`
      have hc : g * c.out⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact c.out_eq)
      have hc' : c.out * g⁻¹ ∈ K := by simpa using K.inv_mem hc
      refine Set.mem_iUnion.2 ⟨c, c.out • a, ⟨a, ha, rfl⟩, ?_⟩
      refine (mkQ_eq_iff Y K).2 ⟨⟨_, hc'⟩, ?_⟩
      simp only
      rw [mul_smul, inv_smul_smul]
  choose t ht using key
  exact IsCoveringMap.mk _ (fun _ ↦ ι) t ht

/-- The covering space `Y/K → X`. -/
def quotient : CoveringSpace X :=
  CoveringSpace.mk' (E := QuotientSpace Y K) (isCoveringMap_quotientProj Y K)

/-- The quotient map `Y ⟶ Y/K`, as a morphism of covering spaces. -/
def toQuotient : Y.obj ⟶ quotient Y K :=
  ObjectProperty.homMk (Over.homMk (TopCat.ofHom ⟨mkQ Y K, continuous_quot_mk⟩) (by ext; rfl))

@[simp] lemma toQuotient_apply (a : Y.obj.total) : (toQuotient Y K).hom.left a = mkQ Y K a := rfl

/-- `Y/K` is path-connected and locally path-connected. -/
lemma isConnected_quotient : CoveringSpace.isConnected X (quotient Y K) :=
  ⟨(Quot.mk_surjective (r := orbitRel K Y.obj.total)).pathConnectedSpace continuous_quot_mk,
    inferInstanceAs (LocallyPathConnectedSpace (Quot (orbitRel K Y.obj.total)))⟩

/-- `Y/K`, as a connected covering space. -/
def quotientConnected : ConnectedCoveringSpace X := ⟨quotient Y K, isConnected_quotient Y K⟩

/-! ### The subgroup `Aut(Y|Z)` of an intermediate covering -/

variable {Y}

/-- For an intermediate covering `f : Y ⟶ Z`, the subgroup `Aut(Y|Z)` of deck transformations
`h` of `Y` with `f ∘ h = f`. -/
def deckOver {Z : CoveringSpace X} (f : Y.obj ⟶ Z) : Subgroup Y.obj.Deck where
  carrier := {h | h.asIso.hom ≫ f = f}
  one_mem' := by simp
  mul_mem' {h k} hh hk := by
    simp only [Set.mem_ofPred_eq, Aut.mul_asIso, Iso.trans_hom, Category.assoc] at *
    rw [hh, hk]
  inv_mem' {h} hh := by
    simp only [Set.mem_ofPred_eq, Aut.inv_asIso, Iso.symm_hom] at *
    rw [Iso.inv_comp_eq, hh]

omit [PathConnectedSpace X] in
lemma mem_deckOver_iff {Z : CoveringSpace X} (f : Y.obj ⟶ Z) (y : Y.obj.total)
    (h : Y.obj.Deck) : h ∈ deckOver f ↔ f.hom.left (h • y) = f.hom.left y :=
  ⟨fun hh ↦ congr_arg (fun φ : Y.obj ⟶ Z ↦ φ.hom.left y) hh, fun hh ↦
    hom_ext_of_apply_eq (f := h.asIso.hom ≫ f) y hh⟩

omit [PathConnectedSpace X] in
lemma deckOver_comp_iso {Z Z' : CoveringSpace X} (f : Y.obj ⟶ Z) (e : Z ≅ Z') :
    deckOver (f ≫ e.hom) = deckOver f := by
  ext h
  change h.asIso.hom ≫ f ≫ e.hom = f ≫ e.hom ↔ h.asIso.hom ≫ f = f
  rw [← Category.assoc, cancel_mono]

omit [PathConnectedSpace X] in
/-- `Aut(Y|Z)` acts transitively on the fibres of `f : Y → Z`. -/
theorem exists_mem_deckOver_smul_eq {Z : CoveringSpace X} (f : Y.obj ⟶ Z) {y₁ y₂ : Y.obj.total}
    (h : f.hom.left y₁ = f.hom.left y₂) : ∃ g ∈ deckOver f, g • y₁ = y₂ := by
  have : Y.obj.proj y₁ = Y.obj.proj y₂ := by
    rw [← proj_hom_left_apply f y₁, ← proj_hom_left_apply f y₂, h]
  obtain ⟨g, hg⟩ := Y.property.2 y₁ y₂ this
  exact ⟨g, (mem_deckOver_iff f y₁ g).2 (by rw [hg, h]), hg⟩

/-- An intermediate covering map `f : Y → Z` (with `Z` connected) is surjective. -/
theorem left_surjective {Z : ConnectedCoveringSpace X} (f : Y.obj ⟶ Z.obj) :
    Function.Surjective f.hom.left := fun z ↦ by
  obtain ⟨y, hy⟩ := proj_surjective Y (Z.obj.proj z)
  let y₀ : Y.obj.fiber (Z.obj.proj z) := ⟨y, hy⟩
  let z₀ : Z.obj.fiber (Z.obj.proj z) := ⟨z, rfl⟩
  obtain ⟨γ, hγ⟩ := exists_smul_eq (FundamentalGroup X (Z.obj.proj z)) (fiberMap f _ y₀) z₀
  refine ⟨(γ • y₀).val, ?_⟩
  rw [← fiberMap_smul] at hγ
  exact congr_arg Subtype.val hγ

omit [PathConnectedSpace X] in
lemma isLocalHomeomorph_left {Z : CoveringSpace X} (f : Y.obj ⟶ Z) :
    IsLocalHomeomorph f.hom.left :=
  IsLocalHomeomorph.of_comp (g := Z.proj)
    (by convert Y.obj.isCoveringMap_proj.isLocalHomeomorph using 1; ext; simp)
    Z.isCoveringMap_proj.isLocalHomeomorph f.hom.left.hom.continuous

/-- **`f : Y → Z` is a Galois covering**: it is the quotient covering map by `Aut(Y|Z)`. -/
theorem isQuotientCoveringMap_left {Z : ConnectedCoveringSpace X} (f : Y.obj ⟶ Z.obj) :
    IsQuotientCoveringMap f.hom.left (deckOver f) where
  toIsQuotientMap := (isLocalHomeomorph_left f).isOpenMap.isQuotientMap
    f.hom.left.hom.continuous (left_surjective f)
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · intro h
      obtain ⟨g, hg, rfl⟩ := exists_mem_deckOver_smul_eq f h.symm
      exact ⟨⟨g, hg⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact (mem_deckOver_iff f e₂ k).1 k.2
  disjoint e := by
    obtain ⟨U, hU, hdisj⟩ := (isQuotientCoveringMap_proj Y).disjoint e
    exact ⟨U, hU, fun k hk ↦ Subtype.ext (hdisj k hk)⟩

theorem isCoveringMap_left {Z : ConnectedCoveringSpace X} (f : Y.obj ⟶ Z.obj) :
    IsCoveringMap f.hom.left :=
  (isQuotientCoveringMap_left f).isCoveringMap

/-! ### `Z ≅ Y/Aut(Y|Z)` -/

/-- The map `Y/Aut(Y|Z) → Z` induced by `f`. -/
def quotientLift {Z : CoveringSpace X} (f : Y.obj ⟶ Z) : quotient Y (deckOver f) ⟶ Z :=
  ObjectProperty.homMk (Over.homMk (TopCat.ofHom
    ⟨Quotient.lift f.hom.left fun a b hab ↦ by
      obtain ⟨k, rfl⟩ := orbitRel_apply.1 hab
      exact (mem_deckOver_iff f b k).1 k.2,
    continuous_quot_lift _ f.hom.left.hom.continuous⟩) (by
      ext z
      obtain ⟨y, rfl⟩ := Quot.mk_surjective z
      exact proj_hom_left_apply f y))

@[simp] lemma quotientLift_mkQ {Z : CoveringSpace X} (f : Y.obj ⟶ Z) (y : Y.obj.total) :
    (quotientLift f).hom.left (mkQ Y (deckOver f) y) = f.hom.left y := rfl

lemma isIso_quotientLift_left {Z : ConnectedCoveringSpace X} (f : Y.obj ⟶ Z.obj) :
    IsIso (quotientLift f).hom.left := by
  apply TopCat.isIso_of_bijective_of_isOpenMap
  · refine ⟨fun z z' h ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := Quot.mk_surjective z
      obtain ⟨y', rfl⟩ := Quot.mk_surjective z'
      obtain ⟨g, hg, rfl⟩ := exists_mem_deckOver_smul_eq f h.symm
      exact (mkQ_eq_iff Y _).2 ⟨⟨g, hg⟩, rfl⟩
    · obtain ⟨y, rfl⟩ := left_surjective f z
      exact ⟨mkQ Y _ y, rfl⟩
  · intro O hO
    have : (quotientLift f).hom.left '' O = f.hom.left '' (mkQ Y (deckOver f) ⁻¹' O) := by
      ext v
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨y, rfl⟩ := Quot.mk_surjective z
        exact ⟨y, hz, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, rfl⟩
    rw [this]
    exact (isLocalHomeomorph_left f).isOpenMap _ (hO.preimage continuous_quot_mk)

/-- **`Z ≅ Y/Aut(Y|Z)`** for an intermediate connected covering `f : Y ⟶ Z`. -/
def quotientIso {Z : ConnectedCoveringSpace X} (f : Y.obj ⟶ Z.obj) :
    quotient Y (deckOver f) ≅ Z.obj :=
  have := isIso_quotientLift_left f
  ObjectProperty.isoMk _ (Over.isoMk (asIso (quotientLift f).hom.left) (Over.w (quotientLift f).hom))

@[reassoc (attr := simp)]
lemma toQuotient_quotientIso_hom {Z : ConnectedCoveringSpace X} (f : Y.obj ⟶ Z.obj) :
    toQuotient Y (deckOver f) ≫ (quotientIso f).hom = f := by
  ext y; rfl

variable (Y) in
/-- **`Aut(Y|(Y/K)) = K`** (Proposition 1.2.14 of the thesis). -/
theorem deckOver_toQuotient : deckOver (toQuotient Y K) = K := by
  ext h
  let y : Y.obj.total := Classical.arbitrary _
  rw [mem_deckOver_iff _ y]
  change mkQ Y K (h • y) = mkQ Y K y ↔ h ∈ K
  rw [mkQ_eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [← Deck.eq_of_smul_eq y hk]
    exact k.2
  · intro hh
    exact ⟨⟨h, hh⟩, rfl⟩

/-! ### The bijection -/

variable (Y) in
/-- An intermediate covering: a connected covering space `Z` with a morphism `Y ⟶ Z`. -/
structure Intermediate where
  /-- The intermediate covering space. -/
  Z : ConnectedCoveringSpace X
  /-- The map from `Y`. -/
  f : Y.obj ⟶ Z.obj

variable (Y) in
/-- Two intermediate coverings are equivalent if they are isomorphic under `Y`. -/
def Intermediate.setoid : Setoid (Intermediate Y) where
  r A B := ∃ e : A.Z.obj ≅ B.Z.obj, A.f ≫ e.hom = B.f
  iseqv :=
    { refl A := ⟨Iso.refl _, by simp⟩
      symm := fun ⟨e, he⟩ ↦ ⟨e.symm, by rw [← he]; simp⟩
      trans := fun ⟨e, he⟩ ⟨e', he'⟩ ↦ ⟨e ≪≫ e', by rw [Iso.trans_hom, ← Category.assoc, he, he']⟩ }

variable (Y) in
/-- **Main classification of coverings** (Theorem 1.2.19 of the thesis): for a Galois covering
`Y → X` with deck group `G`, `K ↦ Y/K` and `Z ↦ Aut(Y|Z)` are inverse bijections between
subgroups of `G` and intermediate connected coverings up to isomorphism under `Y`. -/
def subgroupEquivIntermediate :
    Subgroup Y.obj.Deck ≃ Quotient (Intermediate.setoid Y) where
  toFun K := Quotient.mk _ ⟨quotientConnected Y K, toQuotient Y K⟩
  invFun := Quotient.lift (fun A ↦ deckOver A.f) fun A B ⟨e, he⟩ ↦ by
    show deckOver A.f = deckOver B.f
    rw [← he, deckOver_comp_iso]
  left_inv K := deckOver_toQuotient Y K
  right_inv := Quotient.ind fun A ↦ Quotient.sound ⟨quotientIso A.f, toQuotient_quotientIso_hom A.f⟩

/-! ### Galois intermediate coverings -/

section Normal

variable {Z : ConnectedCoveringSpace X} (f : Y.obj ⟶ Z.obj) {x : X} (y₀ : Y.obj.fiber x)

omit [PathConnectedSpace X] in
/-- The stabiliser of `f y₀` in `π₁(X, x)` is the preimage of `Aut(Y|Z)` under
`π₁(X, x) → Deck(Y)`. -/
theorem stabilizer_fiberMap_eq_comap :
    stabilizer (FundamentalGroup X x) (fiberMap f x y₀) = (deckOver f).comap (toDeck Y y₀) := by
  ext γ
  rw [mem_stabilizer_iff, Subgroup.mem_comap, mem_deckOver_iff f y₀.val,
    ← Deck.coe_smul_fiber, toDeck_smul, ← coe_fiberMap, ← coe_fiberMap, ← Subtype.ext_iff,
    fiberMap_smul, inv_smul_eq_iff, eq_comm]

/-- **`Z` is Galois if and only if `Aut(Y|Z)` is normal in `Deck(Y)`.** -/
theorem isGalois_iff_deckOver_normal : isGalois X Z.obj ↔ (deckOver f).Normal := by
  let y : Y.obj.total := Classical.arbitrary _
  let y₀ : Y.obj.fiber (Y.obj.proj y) := ⟨y, rfl⟩
  rw [isGalois_iff_stabilizer_normal Z (fiberMap f _ y₀), stabilizer_fiberMap_eq_comap,
    Subgroup.normal_comap_iff_of_surjective (toDeck_surjective Y y₀)]

/-- **If `Z` is Galois, `Deck(Z) ≃ Deck(Y) ⧸ Aut(Y|Z)`.** -/
def deckQuotientEquiv (hZ : isGalois X Z.obj) [(deckOver f).Normal] :
    Y.obj.Deck ⧸ deckOver f ≃* Z.obj.Deck :=
  let y : Y.obj.total := Classical.arbitrary _
  let y₀ : Y.obj.fiber (Y.obj.proj y) := ⟨y, rfl⟩
  let Zg : GaloisCoveringSpace X := ⟨Z.obj, hZ⟩
  let z₀ : Zg.obj.fiber (Y.obj.proj y) := fiberMap f _ y₀
  let φ := (QuotientGroup.mk' (deckOver f)).comp (toDeck Y y₀)
  have hφ : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective _).comp (toDeck_surjective Y y₀)
  have hker : φ.ker = stabilizer (FundamentalGroup X (Y.obj.proj y)) z₀ := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact (stabilizer_fiberMap_eq_comap f y₀).symm
  (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans (quotientStabilizerEquivDeck Zg z₀))

end Normal

end GaloisCoveringSpace

end TopCat

end

end
