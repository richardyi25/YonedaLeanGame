import Game.Levels.World2.L06_MapIso

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 7

Title "Full and faithful functors"

Introduction "
Consider a functor `F: C ⥤ D`. We call the functor full if for each pair of objects `X` and `Y` in `C`, for each morphism `g: F.obj X ⟶ F.obj Y` in `D`, there exists a morphism `f: X ⟶ Y` that `F` maps to `g`. Here's the definition in Lean:
```
def Functor.Full {C : Type u} {D : Type v} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∀ {X Y : C} (g : F.obj X ⟶ F.obj Y), ∃ f : X ⟶ Y, F.map f = g`
```

Similarly, we call the functor faithful if for each pair of objects `X` and `Y` in `C`, for each pairs of morphisms `f, g: X ⟶ Y` in `C`, if `F` maps `f` and `g` to the same morphism, then `f = g`. Here's the definition in Lean:
```
def Functor.Faithful {C : Type u} {D : Type v} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∀ {X Y : C} {f g : X ⟶ Y}, F.map f = F.map g → f = g
```

These definitions are similar to the definitions of surjectivity and injectivity for ordinary functions, but pay attention to the order of for-all statements. Fullness and faithfulness are only statements about surjectivity and injectivity within the morphisms from `X` to `Y` and the morphisms from `F.obj X` to `F.obj Y` across all `X` and `Y`, pointwise. Nothing is said about whether `F.obj` sends multiple objects in `C` to the same object in `D`, or whether `F.obj` sends any object in `C` to any given object in `D` at all.

Start by proving that the identity functor is full and faithful (such functors are also usually called \"fully faithful\").
"

/-- As usual, you can use `unfold` on `Full` and `Faithful` to get its underlying definition.
-/
Statement {C : Type u} [Category C] :
    (Functor.id C).Full ∧ (Functor.id C).Faithful := by
  constructor
  · unfold Yoneda.Functor.Full
    intro X Y g
    exact ⟨g, rfl⟩
  · unfold Yoneda.Functor.Faithful
    intro X Y f g h
    exact h

theorem Yoneda.Functor.id_full_and_faithful {C : Type u} [Category C] :
    (Functor.id C).Full ∧ (Functor.id C).Faithful := by
  constructor
  · unfold Yoneda.Functor.Full
    intro X Y g
    exact ⟨g, rfl⟩
  · unfold Yoneda.Functor.Faithful
    intro X Y f g h
    exact h

NewTheorem Yoneda.Functor.id_full_and_faithful
DisabledTheorem Yoneda.Functor.id_full_and_faithful
