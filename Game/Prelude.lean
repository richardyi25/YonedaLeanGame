import Std

/-!
# Prelude for World 1

Shared definitions and notations used by the World 1 levels. These are provided
to the player; only the declarations marked as levels in `Game/Levels/World1/`
are exercises.
-/

set_option autoImplicit false

universe u v w

/-- A map is bijective when it is both injective and surjective. -/
def Function.Bijective {α : Sort u} {β : Sort v} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

namespace Yoneda

/-- A monoid. -/
class Monoid (M : Type u) extends Mul M, One M where
  mul_assoc : ∀ a b c : M, (a * b) * c = a * (b * c)
  one_mul : ∀ a : M, 1 * a = a
  mul_one : ∀ a : M, a * 1 = a

/-- The data of a category: objects, hom-types, identities and composition.

Leinster: Definition 1.1.1 (data).
-/
class CategoryStruct (C : Type u) where
  Hom : C → C → Type v
  id : (X : C) → Hom X X
  comp : {X Y Z : C} → Hom X Y → Hom Y Z → Hom X Z

/-- The axioms of a category: left identity, right identity and associativity.

Leinster: Definition 1.1.1 (axioms).
-/
class Category (C : Type u) extends CategoryStruct C where
  id_comp : ∀ {X Y : C} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : C} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : C} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
      comp (comp f g) h = comp f (comp g h)

infixr:20 " ⟶ " => CategoryStruct.Hom
infixr:80 " ≫ " => CategoryStruct.comp
notation "𝟙" X:max => CategoryStruct.id X

/-- The category of types (`Set`): types with functions as morphisms.

Leinster: Examples 1.1.3 (the category `Set`).
-/
instance : Category (Type u) where
  Hom X Y := X → Y
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Isomorphism, predicate form.

Leinster: Definition 1.1.4.
-/
def IsIso {C : Type u} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y

/-- An isomorphism (bundled).

Leinster: Definition 1.1.4.
-/
structure Iso {C : Type u} [Category C] (X Y : C) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  hom_inv_id : hom ≫ inv = 𝟙 X
  inv_hom_id : inv ≫ hom = 𝟙 Y

infix:20 " ≅ " => Iso

/-- A monoid/group as a one-object category. -/
structure SingleObj (M : Type u) where
  pt : PUnit

namespace SingleObj

def star (M : Type u) : SingleObj M := ⟨PUnit.unit⟩

instance (M : Type u) : Subsingleton (SingleObj M) where
  allEq a b := by cases a; cases b; rfl

instance (M : Type u) : Inhabited (SingleObj M) := ⟨star M⟩

end SingleObj

/-- The category instance on `SingleObj M` coming from a monoid `M`. -/
instance SingleObj.category (M : Type u) [Monoid M] : Category (SingleObj M) where
  Hom _ _ := M
  id _ := 1
  comp f g := g * f
  id_comp f := Monoid.mul_one f
  comp_id f := Monoid.one_mul f
  assoc f g h := by rw [Monoid.mul_assoc]

/-- The opposite (dual) category type: the same objects as `C`.

Leinster: Construction 1.1.9.
-/
structure Op (C : Type u) where
  obj : C

postfix:max "ᵒᵖ" => Op

/-- An object of the slice category `C/c`: an arrow into `c`.

Riehl: Exercise 1.1.iii.
-/
structure Over (C : Type u) [Category C] (c : C) where
  obj : C
  hom : obj ⟶ c

/-- An object of the coslice category `c/C`: an arrow out of `c`.

Riehl: Exercise 1.1.iii.
-/
structure Under (C : Type u) [Category C] (c : C) where
  obj : C
  hom : c ⟶ obj

/-- Postcomposition with `f : X ⟶ Y`: compose an incoming map `Z ⟶ X` with `f`. -/
def postcomp {C : Type u} [Category C] {X Y : C} (f : X ⟶ Y) (Z : C) :
    (Z ⟶ X) → (Z ⟶ Y) :=
  fun g => g ≫ f

/-- Precomposition with `f : X ⟶ Y`: compose `f` before an outgoing map `Y ⟶ Z`. -/
def precomp {C : Type u} [Category C] {X Y : C} (f : X ⟶ Y) (Z : C) :
    (Y ⟶ Z) → (X ⟶ Z) :=
  fun h => f ≫ h

end Yoneda
