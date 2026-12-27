import Game.Levels.World2

/-!
# Prelude for World 3

Shared definitions and supporting lemmas for the World 3 levels. These are
provided to the player; only the declarations marked as levels in
`Game/Levels/World3/` are exercises.
-/

set_option autoImplicit false

open Yoneda

universe u v w x

namespace Yoneda

/-- A natural transformation: components `app X : F.obj X ⟶ G.obj X` together
with the naturality square `F.map f ≫ app Y = app X ≫ G.map f`. -/
structure NatTrans {C : Type u} [Category C] {D : Type v} [Category D]
    (F G : C ⥤ D) where
  app : (X : C) → F.obj X ⟶ G.obj X
  naturality : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ app Y = app X ≫ G.map f

namespace NatTrans

variable {C : Type u} {D : Type v} [Category C] [Category D]

/-- Extensionality for natural transformations. -/
@[ext]
theorem ext {F G : C ⥤ D} {α β : NatTrans F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  rw [NatTrans.mk.injEq]
  apply funext
  exact h

end NatTrans

end Yoneda
