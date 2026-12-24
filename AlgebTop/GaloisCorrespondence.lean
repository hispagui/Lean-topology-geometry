/-
Copyright (c) 2026 Loris De Vos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loris De Vos
-/
module

public import AlgebTop.CoveringSpaces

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

end TopCat

end

end
