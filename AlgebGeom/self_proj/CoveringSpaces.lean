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

/-- The property of an object of `Over X` that its structure map is a covering map -/
def isCoveringMap :
  ObjectProperty (Over X) := fun E ↦ IsCoveringMap E.hom

/-- The category of covering spaces of a topological space `X`: the full subcategory of
`Over X` on the covering maps `E ⟶ X`. -/
abbrev CoveringSpace :
  Type (u + 1) :=
    (isCoveringMap X).FullSubcategory

namespace CoveringSpace

variable {X}

/-- Construct a covering space of `X` from a covering map `p : E → X`. -/
@[simps! obj]
def mk' {E : Type u} [TopologicalSpace E] {p : E → X} (hp : IsCoveringMap p) :
  CoveringSpace X :=
    ⟨Over.mk (TopCat.ofHom ⟨p, hp.continuous⟩), hp⟩

/-- The total space of a covering space. -/
abbrev total (E : CoveringSpace X) :
  TopCat.{u} :=
    E.obj.left

/-- The projection of a covering space to the base. -/
abbrev proj (E : CoveringSpace X) :
  E.total ⟶ X :=
    E.obj.hom

/-- The covering map is a projection map. -/
lemma isCoveringMap_proj (E : CoveringSpace X) :
  IsCoveringMap E.proj :=
    E.property

/-- Commutative triangle for morphisms of covering spaces and projection maps,
imports Mathlib.CategoryTheory.Comma.Over.Basic -/
@[reassoc (attr := simp)]
lemma w {E E' : CoveringSpace X} (f : E ⟶ E') :
  f.hom.left ≫ E'.proj = E.proj :=
    Over.w f.hom

/-- Commutative triangle on objects for morphisms of covering spaces and projection maps. -/
@[simp]
lemma proj_hom_left_apply {E E' : CoveringSpace X} (f : E ⟶ E') (e : E.total) :
  E'.proj (f.hom.left e) = E.proj e := by
    rw [← ConcreteCategory.comp_apply, w]

/-- Morphisms in CoveringSpace that agree on their images are equal -/
@[ext]
lemma hom_ext' {E E' : CoveringSpace X} {f g : E ⟶ E'} (h : ∀ e, f.hom.left e = g.hom.left e) :
  f = g :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (TopCat.hom_ext (ContinuousMap.ext h)))



/-! ### Fibres -/

/-- The fibre of a covering space over a point `x : X`. -/
abbrev fiber (E : CoveringSpace X) (x : X) :
  Type u :=
    E.proj ⁻¹' {x}

/-- A morphism of covering spaces sends fibres to fibres. -/
def fiberMap {E E' : CoveringSpace X} (f : E ⟶ E') (x : X) :
  E.fiber x → E'.fiber x :=
    fun e ↦ ⟨f.hom.left e, (proj_hom_left_apply f e).trans e.property⟩

/-- A morphism of covering spaces sends fibres to fibres (setLike version). -/
@[simp]
lemma coe_fiberMap {E E' : CoveringSpace X} (f : E ⟶ E') {x : X} (e : E.fiber x) :
  (fiberMap f x e : E'.total) = f.hom.left e :=
    rfl

/-- The monodromy (path lifting) map between fibres of a covering space. -/
abbrev monodromy (E : CoveringSpace X) {x y : X} (γ : Path.Homotopic.Quotient x y) :
  E.fiber x → E.fiber y :=
    E.isCoveringMap_proj.monodromy γ

/-- **Morphisms of covering spaces commute with monodromy.**
If `f : E ⟶ E'` is a morphism of covering spaces and
`Γ` is the lift to `E` of a path `γ` starting at `e`,
then `f ∘ Γ` is the lift to `E'` of `γ` starting at `f e`,
so `f` sends the endpoint of `Γ` to the endpoint of `f ∘ Γ`. -/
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
def fiberFunctor (x : X) :
  CoveringSpace X ⥤ Type u where
  obj E := E.fiber x
  map f := ↾(fiberMap f x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- If `X` is path-connected, the fibre functor at any point is faithful:
two morphisms of covering spaces that agree on one fibre agree everywhere. -/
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

instance (E : CoveringSpace X) (x : X) :
  MulAction (FundamentalGroup X x) (E.fiber x) :=
    E.isCoveringMap_proj.fundamentalGroupMulAction x

/-- Definition of the `π₁`-action on the fibers:
`[γ] • e` = lift `γx(e)`. -/
lemma smul_def (E : CoveringSpace X) {x : X} (γ : FundamentalGroup X x) (e : E.fiber x) :
  γ • e = E.monodromy γ.asHom e :=
    rfl

/-- Morphisms of covering spaces induce `π₁(X, x)`-equivariant maps on fibres. -/
lemma fiberMap_smul {E E' : CoveringSpace X} (f : E ⟶ E') {x : X} (γ : FundamentalGroup X x)
  (e : E.fiber x) : fiberMap f x (γ • e) = γ • fiberMap f x e :=
    map_monodromy f _ e

variable (X) in
/-- The fibre functor at `x : X`, from covering spaces of `X` to `π₁(X, x)`-sets:
the fundamental group acts on the fibre by monodromy. -/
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

instance faithful_fiberAction [PathConnectedSpace X] (x : X) :
  (fiberAction X x).Faithful :=
  have : (fiberAction X x ⋙ Action.forget _ _).Faithful :=
    Functor.Faithful.of_iso (fiberActionCompForget X x).symm
  Functor.Faithful.of_comp _ (Action.forget (Type u) (FundamentalGroup X x))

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

/-- A loop at `x` that fixes a point `e` of the fibre over `x`
is the image of a loop at `e`: lift it starting at `e`;
the lift ends at `e`, so it is a loop. -/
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

/-! ### Monodromy over the whole fundamental groupoid -/

variable (X) in
/-- The fibre functor for all base points at once:
a covering space `E` of `X` gives a functor`FundamentalGroupoid X ⥤ Type u`
sending `x` to the fibre over `x` and a homotopy class of paths to the monodromy along it.
Morphisms of covering spaces give natural transformations. -/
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

/-- The group of deck transformations of a covering space. -/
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

end TopCat

end

end
