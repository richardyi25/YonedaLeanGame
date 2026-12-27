import Game.Levels.World1.L06_IsoExt

Game "YonedaGame"

open Yoneda

universe u v w

World "World1"
Level 7

Title "Left and right inverses coincide and yield an isomorphism"

Introduction "
Prove that if `f ≫ g = 𝟙 X` and `h ≫ f = 𝟙 Y`, then `g = h` and `g` is an inverse of `f`.

Some more unsolicited advice: if your goal is of the form `a = b`, you can have a more readable (but longer!) proof of this using the following syntax:
```
calc a
  _ = c := by <proof that a = c>
  _ = d := by <proof that c = d>
  _ = e := by <proof that d = e>
  e = b := by <proof that e = b>
```

If you instead want to introduce a hypothesis `h: a = b`, you can do
```
have h : a = b := by calc a
  ... (same as above)
```
"

Statement {C : Type u} [hC : Category C] {X Y : C}
    {f : X ⟶ Y} {g h : Y ⟶ X}
    (hg : f ≫ g = 𝟙 X) (hh : h ≫ f = 𝟙 Y) :
    g = h ∧ IsIso f := by
  have hgh : g = h := by
    calc
      g = 𝟙 Y ≫ g := by rw [Category.id_comp]
      _ = (h ≫ f) ≫ g := by rw [← hh]
      _ = h ≫ (f ≫ g) := by rw [Category.assoc]
      _ = h ≫ 𝟙 X := by rw [hg]
      _ = h := by rw [Category.comp_id]
  refine ⟨hgh, ⟨g, hg, ?_⟩⟩
  rw [hgh]
  exact hh

theorem Yoneda.IsIso.of_left_inv_of_right_inv {C : Type u} [Category C] {X Y : C}
    {f : X ⟶ Y} {g h : Y ⟶ X}
    (hg : f ≫ g = 𝟙 X) (hh : h ≫ f = 𝟙 Y) :
    g = h ∧ IsIso f := by
  have hgh : g = h := by
    calc
      g = 𝟙 Y ≫ g := by rw [Category.id_comp]
      _ = (h ≫ f) ≫ g := by rw [← hh]
      _ = h ≫ (f ≫ g) := by rw [Category.assoc]
      _ = h ≫ 𝟙 X := by rw [hg]
      _ = h := by rw [Category.comp_id]
  refine ⟨hgh, ⟨g, hg, ?_⟩⟩
  rw [hgh]
  exact hh

NewTheorem Yoneda.IsIso.of_left_inv_of_right_inv
DisabledTheorem Yoneda.IsIso.of_left_inv_of_right_inv
