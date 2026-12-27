import Game.Levels.World1

/-!
# Prelude for World 2

Shared definitions and supporting lemmas for the World 2 levels. These are
provided to the player; only the declarations marked as levels in
`Game/Levels/World2/` are exercises.
-/

set_option autoImplicit false

open Yoneda

universe u v w

attribute [simp] Category.id_comp Category.comp_id Category.assoc

@[simp] theorem Yoneda.type_id (X : Type u) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp] theorem Yoneda.type_comp {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
@[simp] theorem Yoneda.op_id_eq {C : Type u} [Category C] (X : Cᵒᵖ) :
    (𝟙 X : X ⟶ X) = 𝟙 X.obj := rfl
@[simp] theorem Yoneda.op_comp_eq {C : Type u} [Category C] {X Y Z : Cᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X ⟶ Z) = (g ≫ f : Z.obj ⟶ X.obj) := rfl
@[simp] theorem Yoneda.prod_id_eq {C : Type u} {D : Type v} [Category C] [Category D]
    (X : C × D) : (𝟙 X : X ⟶ X) = (𝟙 X.1, 𝟙 X.2) := rfl
@[simp] theorem Yoneda.prod_comp_eq {C : Type u} {D : Type v} [Category C] [Category D]
    {X Y Z : C × D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X ⟶ Z) = (f.1 ≫ g.1, f.2 ≫ g.2) := rfl

namespace Yoneda

/-- A functor: an object map and a map on hom-types preserving identities and composition. -/
structure Functor (C : Type u) [Category C] (D : Type v) [Category D] where
  obj : C → D
  map : {X Y : C} → (X ⟶ Y) → (obj X ⟶ obj Y)
  map_id : ∀ X : C, map (𝟙 X) = 𝟙 (obj X)
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    map (f ≫ g) = map f ≫ map g

infixr:20 " ⥤ " => Functor

attribute [simp] Functor.map_id Functor.map_comp

namespace Functor

/-- The identity functor on `C`, fixing objects and arrows. -/
@[reducible] def id (C : Type u) [Category C] : C ⥤ C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The opposite of a functor: `F.op : Cᵒᵖ ⥤ Dᵒᵖ` reverses arrows in both source and target. -/
@[reducible] def op {C : Type u} {D : Type v} [Category C] [Category D]
    (F : C ⥤ D) : Cᵒᵖ ⥤ Dᵒᵖ where
  obj X := Op.mk (F.obj X.obj)
  map {_ _} f := F.map f
  map_id X := F.map_id X.obj
  map_comp {_ _ _} f g := F.map_comp g f

end Functor

/-- An object of the comma category `F ↓ G`. -/
structure Comma {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    (F : D ⥤ C) (G : E ⥤ C) where
  left : D
  right : E
  hom : F.obj left ⟶ G.obj right

/-- A contravariant functor `C → D` is a functor `Cᵒᵖ ⥤ D`. -/
abbrev Contravariant (C : Type u) (D : Type v) [Category C] [Category D] := Cᵒᵖ ⥤ D

/-- A presheaf on `C` is a contravariant functor `Cᵒᵖ ⥤ Type`. -/
abbrev Presheaf (C : Type u) [Category C] := Cᵒᵖ ⥤ Type v

/-- A functor is full when every arrow between images is in the image of `F.map`. -/
def Functor.Full {C : Type u} {D : Type v} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∀ {X Y : C} (g : F.obj X ⟶ F.obj Y), ∃ f : X ⟶ Y, F.map f = g

/-- A functor is faithful when `F.map` is injective on each hom-type. -/
def Functor.Faithful {C : Type u} {D : Type v} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∀ {X Y : C} {f g : X ⟶ Y}, F.map f = F.map g → f = g

end Yoneda
