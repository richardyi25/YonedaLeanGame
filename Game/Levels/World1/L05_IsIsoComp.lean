import Game.Levels.World1.L04_IsIsoId

Game "YonedaGame"

open Yoneda

universe u v w

World "World1"
Level 5

Title "Composites of isomorphisms are isomorphisms"

Introduction "
Prove that if `f : X ⟶ Y` has inverse `f⁻¹` and `g : Y ⟶ Z` has inverse `g⁻¹`, then `g⁻¹ ≫ f⁻¹` is a two-sided inverse of `f ≫ g`, and therefore `f ≫ g` is an isomorphism.
"

/-- - Use `rcases hf` to unpack the `IsIso` in the `hf` (and for `hg`). If you want control over the names of the hypotheses and object, use `rcases hf with ⟨ a, b, c ⟩` where `a`, `b`, and `c` are the names you want. You can type `⟨` by typing `\<` and `⟩` with `\>`
- By the way, you can type `⟫` with `\gg` and `⟶` with `\-->`
-/
Statement {C : Type u} [hC : Category C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsIso f) (hg : IsIso g) : IsIso (f ≫ g) := by
  rcases hf with ⟨f', i₁, i₂⟩
  rcases hg with ⟨g', i₃, i₄⟩
  refine ⟨g' ≫ f', ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc g g' f', i₃, Category.id_comp, i₁]
  · rw [Category.assoc, ← Category.assoc f' f g, i₂, Category.id_comp, i₄]

theorem Yoneda.IsIso.comp {C : Type u} [Category C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsIso f) (hg : IsIso g) : IsIso (f ≫ g) := by
  rcases hf with ⟨f', i₁, i₂⟩
  rcases hg with ⟨g', i₃, i₄⟩
  refine ⟨g' ≫ f', ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc g g' f', i₃, Category.id_comp, i₁]
  · rw [Category.assoc, ← Category.assoc f' f g, i₂, Category.id_comp, i₄]

NewTheorem Yoneda.IsIso.comp
DisabledTheorem Yoneda.IsIso.comp
