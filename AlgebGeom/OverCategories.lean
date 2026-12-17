/-
Epimorphisms in slice categories

This file only *imports* Mathlib, so it works with any recent Mathlib.
The theorems live in the namespace `SliceEpi`, so they never clash with
names that are already in Mathlib.

If everything is fine, VS Code shows no red squiggles, and the `#check`
lines at the bottom print the statements in the Lean Infoview.
-/
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.Tactic.Translate.ToDual

open CategoryTheory Limits

attribute [to_dual existing Under.instIsRightAdjointForget] Over.instIsLeftAdjointForget

namespace SliceEpi

universe v u
variable {C : Type u} [Category.{v} C]

/-! ## Over X: epimorphisms, assuming binary products -/

section Over

variable [HasBinaryProducts C] {X : C}   /- in Mathlib.CategoryTheory.Comma.Over.Pullback-/

/-- If `k` is an epimorphism in `Over X`, then `k.left` is an epimorphism (in C).
`Over.forget X` is a left adjoint (of `Over.star X`), and left adjoints preserve epis. -/
@[to_dual mono_right_of_mono
/-- If `k` is mono in `Under X`, then `k.right` is mono (assuming binary coproducts). -/]
theorem epi_left_of_epi {f g : Over X} (k : f ⟶ g) [Epi k] : Epi k.left :=
  (Over.forget X).map_epi k

/-- Thus `k` is epi in `Over X` if and only if `k.left` is epi in `C`. -/
@[to_dual mono_iff_mono_right]
theorem epi_iff_epi_left {f g : Over X} (k : f ⟶ g) : Epi k ↔ Epi k.left :=
  ⟨fun _ ↦ epi_left_of_epi k, fun _ ↦ Over.epi_of_epi_left k⟩

end Over

end SliceEpi

-- Hover over these, or look at the Infoview, to see the statements.
#check @SliceEpi.epi_left_of_epi
#check @SliceEpi.epi_iff_epi_left
#check @SliceEpi.mono_right_of_mono
#check @SliceEpi.mono_iff_mono_right
