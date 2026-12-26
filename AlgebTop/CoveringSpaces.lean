/-
Copyright (c) 2026 Loris De Vos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loris De Vos
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Action.Concrete

/-!
# The category of covering spaces and the fibre functor

Let `X` be a topological space. We define the category `TopCat.CoveringSpace X` of covering
spaces of `X`: it is the full subcategory of the slice category `Over X` (in `TopCat`) on the
objects `p : E ⟶ X` such that `p` is a covering map. Morphisms of covering spaces are just
continuous maps over `X`.

For every point `x : X`, the fibre `p ⁻¹' {x}` of a covering space carries a left action of the
fundamental group `π₁(X, x)` by monodromy (path lifting), see
`IsCoveringMap.fundamentalGroupMulAction`. Morphisms of covering spaces commute with
monodromy, so taking the fibre at `x` is a functor to `π₁(X, x)`-sets.

## Main definitions

* `TopCat.isCoveringMap X`: the property of an object of `Over X` that its structure map is a
  covering map.
* `TopCat.CoveringSpace X`: the category of covering spaces of `X`.
* `TopCat.CoveringSpace.fiberFunctor x : CoveringSpace X ⥤ Type u`: the fibre over `x`.
* `TopCat.CoveringSpace.fiberAction x : CoveringSpace X ⥤ Action (Type u) (FundamentalGroup X x)`:
  the fibre over `x`, as a `π₁(X, x)`-set via monodromy.
* `TopCat.CoveringSpace.monodromyFunctor : CoveringSpace X ⥤ (FundamentalGroupoid X ⥤ Type u)`:
  the version of the fibre functor for all base points at once, landing in functors out of the
  fundamental groupoid.

## Main results

* `TopCat.CoveringSpace.map_monodromy`: morphisms of covering spaces commute with monodromy.
* `TopCat.CoveringSpace.monodromyFunctor` is faithful.
* If `X` is path-connected, `TopCat.CoveringSpace.fiberFunctor x` and
  `TopCat.CoveringSpace.fiberAction x` are faithful.

## Future work

When `X` is connected, locally path-connected and semilocally simply connected, `fiberAction x`
is an equivalence of categories (the Galois correspondence for covering spaces).
-/

universe u

noncomputable section

@[expose] public section

open CategoryTheory Topology

namespace TopCat

variable (X : TopCat.{u})

/-- The property of an object of `Over X` that its structure map is a covering map. -/
def isCoveringMap : ObjectProperty (Over X) := fun E ↦ IsCoveringMap E.hom

/-- The category of covering spaces of a topological space `X`: the full subcategory of
`Over X` on the covering maps `E ⟶ X`. -/
abbrev CoveringSpace : Type (u + 1) := (isCoveringMap X).FullSubcategory

namespace CoveringSpace

variable {X}

/-- Construct a covering space of `X` from a covering map `p : E → X`. -/
@[simps! obj]
def mk' {E : Type u} [TopologicalSpace E] {p : E → X} (hp : IsCoveringMap p) : CoveringSpace X :=
  ⟨Over.mk (TopCat.ofHom ⟨p, hp.continuous⟩), hp⟩

/-- The total space of a covering space. -/
abbrev total (E : CoveringSpace X) : TopCat.{u} := E.obj.left

/-- The projection of a covering space to the base. -/
abbrev proj (E : CoveringSpace X) : E.total ⟶ X := E.obj.hom

lemma isCoveringMap_proj (E : CoveringSpace X) : IsCoveringMap E.proj := E.property

@[reassoc (attr := simp)]
lemma w {E E' : CoveringSpace X} (f : E ⟶ E') : f.hom.left ≫ E'.proj = E.proj :=
  Over.w f.hom

@[simp]
lemma proj_hom_left_apply {E E' : CoveringSpace X} (f : E ⟶ E') (e : E.total) :
    E'.proj (f.hom.left e) = E.proj e := by
  rw [← ConcreteCategory.comp_apply, w]

@[ext]
lemma hom_ext' {E E' : CoveringSpace X} {f g : E ⟶ E'} (h : ∀ e, f.hom.left e = g.hom.left e) :
    f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (TopCat.hom_ext (ContinuousMap.ext h)))

/-! ### Fibres -/

/-- The fibre of a covering space over a point `x : X`. -/
abbrev fiber (E : CoveringSpace X) (x : X) : Type u := E.proj ⁻¹' {x}

/-- A morphism of covering spaces sends fibres to fibres. -/
def fiberMap {E E' : CoveringSpace X} (f : E ⟶ E') (x : X) : E.fiber x → E'.fiber x :=
  fun e ↦ ⟨f.hom.left e, (proj_hom_left_apply f e).trans e.property⟩

@[simp]
lemma coe_fiberMap {E E' : CoveringSpace X} (f : E ⟶ E') {x : X} (e : E.fiber x) :
    (fiberMap f x e : E'.total) = f.hom.left e :=
  rfl

/-- The monodromy (path lifting) map between fibres of a covering space. -/
abbrev monodromy (E : CoveringSpace X) {x y : X} (γ : Path.Homotopic.Quotient x y) :
    E.fiber x → E.fiber y :=
  E.isCoveringMap_proj.monodromy γ

/-- **Morphisms of covering spaces commute with monodromy.** If `f : E ⟶ E'` is a morphism of
covering spaces and `Γ` is the lift to `E` of a path `γ` starting at `e`, then `f ∘ Γ` is the lift
to `E'` of `γ` starting at `f e`, so `f` sends the endpoint of `Γ` to the endpoint of `f ∘ Γ`. -/
theorem map_monodromy {E E' : CoveringSpace X} (f : E ⟶ E') {x y : X}
    (γ : Path.Homotopic.Quotient x y) (e : E.fiber x) :
    fiberMap f y (E.monodromy γ e) = E'.monodromy γ (fiberMap f x e) := by
  induction γ with | mk γ
  apply Subtype.ext
  rw [coe_fiberMap, IsCoveringMap.coe_monodromy_mk]
  symm
  refine E'.isCoveringMap_proj.monodromy_eq_apply_one (Γ := f.hom.left.hom.comp _) ?_ ?_
  · ext t
    simp only [Function.comp_apply, ContinuousMap.comp_apply, proj_hom_left_apply]
    exact congr_fun (E.isCoveringMap_proj.liftPath_lifts _ _ _) t
  · simp [IsCoveringMap.liftPath_zero]

/-! ### The fibre functor to sets -/

variable (X) in
/-- The fibre functor `CoveringSpace X ⥤ Type u` at a point `x : X`. -/
@[simps]
def fiberFunctor (x : X) : CoveringSpace X ⥤ Type u where
  obj E := E.fiber x
  map f := ↾(fiberMap f x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- If `X` is path-connected, the fibre functor at any point is faithful: two morphisms of
covering spaces that agree on one fibre agree everywhere. -/
instance faithful_fiberFunctor [PathConnectedSpace X] (x : X) :
    (fiberFunctor X x).Faithful where
  map_injective {E E'} f g h := by
    ext e
    have hfg (e₀ : E.fiber x) : fiberMap f x e₀ = fiberMap g x e₀ :=
      congr_arg (fun φ : E.fiber x ⟶ E'.fiber x ↦ φ e₀) h
    -- transport `e` to the fibre over `x` along some path, and use that monodromy is injective
    let γ : Path.Homotopic.Quotient (E.proj e) x :=
      .mk (PathConnectedSpace.joined (E.proj e) x).somePath
    have := map_monodromy f γ ⟨e, rfl⟩
    rw [hfg, map_monodromy g γ ⟨e, rfl⟩] at this
    exact congr_arg Subtype.val ((E'.isCoveringMap_proj.monodromy_bijective γ).1 this.symm)

/-! ### The fibre functor to `π₁`-sets -/

instance (E : CoveringSpace X) (x : X) : MulAction (FundamentalGroup X x) (E.fiber x) :=
  E.isCoveringMap_proj.fundamentalGroupMulAction x

lemma smul_def (E : CoveringSpace X) {x : X} (γ : FundamentalGroup X x) (e : E.fiber x) :
    γ • e = E.monodromy γ.asHom e :=
  rfl

/-- Morphisms of covering spaces induce `π₁(X, x)`-equivariant maps on fibres. -/
lemma fiberMap_smul {E E' : CoveringSpace X} (f : E ⟶ E') {x : X} (γ : FundamentalGroup X x)
    (e : E.fiber x) : fiberMap f x (γ • e) = γ • fiberMap f x e :=
  map_monodromy f _ e

variable (X) in
/-- The fibre functor at `x : X`, from covering spaces of `X` to `π₁(X, x)`-sets: the
fundamental group acts on the fibre by monodromy. -/
@[simps]
def fiberAction (x : X) : CoveringSpace X ⥤ Action (Type u) (FundamentalGroup X x) where
  obj E := Action.ofMulAction (FundamentalGroup X x) (E.fiber x)
  map f :=
    { hom := ↾(fiberMap f x)
      comm γ := by
        ext e
        exact fiberMap_smul f γ e }

variable (X) in
/-- Forgetting the `π₁(X, x)`-action on the fibre gives back the fibre functor to sets. -/
def fiberActionCompForget (x : X) :
    fiberAction X x ⋙ Action.forget (Type u) (FundamentalGroup X x) ≅ fiberFunctor X x :=
  Iso.refl _

instance faithful_fiberAction [PathConnectedSpace X] (x : X) : (fiberAction X x).Faithful :=
  have : (fiberAction X x ⋙ Action.forget _ _).Faithful :=
    Functor.Faithful.of_iso (fiberActionCompForget X x).symm
  Functor.Faithful.of_comp _ (Action.forget (Type u) (FundamentalGroup X x))

/-! ### Monodromy over the whole fundamental groupoid -/

variable (X) in
/-- The fibre functor for all base points at once: a covering space `E` of `X` gives a functor
`FundamentalGroupoid X ⥤ Type u` sending `x` to the fibre over `x` and a homotopy class of paths
to the monodromy along it. Morphisms of covering spaces give natural transformations. -/
@[simps]
def monodromyFunctor : CoveringSpace X ⥤ (FundamentalGroupoid X ⥤ Type u) where
  obj E := E.isCoveringMap_proj.monodromyFunctor
  map f :=
    { app x := ↾(fiberMap f x.as)
      naturality x y γ := by
        ext e
        exact map_monodromy f γ e }

instance : (monodromyFunctor X).Faithful where
  map_injective {E E'} f g h := by
    ext e
    have := congr_arg (fun α ↦ α.app ⟨E.proj e⟩ ⟨e, rfl⟩) h
    exact congr_arg Subtype.val this

end CoveringSpace

end TopCat

end

end
