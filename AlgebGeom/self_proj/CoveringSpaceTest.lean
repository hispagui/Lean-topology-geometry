module

import AlgebGeom.self_proj.GaloisCorrespondence
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Covering.Quotient
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Defs

open CategoryTheory TopCat

noncomputable section

/-! ### The covering `ℝ → ℝ / ℤ` -/

/-- The base: the circle `ℝ / ℤ` as a topological space. -/
def S1 : TopCat.{0} := TopCat.of (AddCircle (1 : ℝ))

instance : PathConnectedSpace S1 := inferInstanceAs (PathConnectedSpace (AddCircle (1 : ℝ)))

/-- The universal cover of the circle, as an object of `CoveringSpace S1`. -/
def realLine : CoveringSpace S1 :=
  CoveringSpace.mk' (X := S1) (AddCircle.isCoveringMap_coe (1 : ℝ))

-- The fibre over `x` is the set of real numbers mapping to `x`.
example (x : S1) : (CoveringSpace.fiberFunctor S1 x).obj realLine =
    ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {x} := rfl

-- `π₁(S¹, x)` acts on that fibre by monodromy.
example (x : S1) : MulAction (FundamentalGroup S1 x) (realLine.fiber x) := inferInstance

-- The fibre functors are faithful, because the circle is path-connected.
example (x : S1) : (CoveringSpace.fiberAction S1 x).Faithful := inferInstance
example (x : S1) : (CoveringSpace.fiberFunctor S1 x).Faithful := inferInstance

instance : PathConnectedSpace realLine.total := inferInstanceAs (PathConnectedSpace ℝ)
instance : LocallyPathConnectedSpace realLine.total :=
  inferInstanceAs (LocallyPathConnectedSpace ℝ)

-- `ℝ` is path-connected, so `π₁(S¹, x)` acts transitively on the fibre.
example (x : S1) : MulAction.IsPretransitive (FundamentalGroup S1 x) (realLine.fiber x) :=
  inferInstance

/-- `ℝ → S¹` as a connected covering space. -/
def realLine' : ConnectedCoveringSpace S1 := ⟨realLine, inferInstance, inferInstance⟩

-- Endomorphisms of `ℝ → S¹` over `S¹` are the same as `π₁`-equivariant self-maps of a fibre.
example (x : S1) :
    (realLine' ⟶ realLine') ≃
      ((ConnectedCoveringSpace.fiberAction S1 x).obj realLine' ⟶
        (ConnectedCoveringSpace.fiberAction S1 x).obj realLine') :=
  (ConnectedCoveringSpace.fullyFaithfulFiberAction x).homEquiv






/- # Galois coverings -/

universe u

namespace TopCat
namespace CoveringSpace

variable (X : TopCat.{u})



/- D = "Hom set" of all deck transformations (commuting) -/

/-- The deck transformation group of a covering `E → X`:
is the group of automorphisms -/
abbrev Deck (E : CoveringSpace X) :
  Type u :=
  Aut E

instance (E : CoveringSpace X) :
  MulAction E.Deck E.total where
  smul h e := h.asIso.hom.hom.left e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma Deck.smul_def {E : CoveringSpace X} (h : E.Deck) (e : E.total) :
  h • e = h.asIso.hom.hom.left e :=
    rfl

@[simp]
lemma Deck.proj_smul {E : CoveringSpace X} (h : E.Deck) (e : E.total) :
  E.proj (h • e) = E.proj e :=
    proj_hom_left_apply h.asIso.hom e



example (E : CoveringSpace X) : Group E.Deck := inferInstance




structure IsGalois (E : CoveringSpace X):
Prop where
  connected : ConnectedSpace E.total
  surjective : Function.Surjective E.proj




end CoveringSpace
end TopCat

end
