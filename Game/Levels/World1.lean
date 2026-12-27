import Game.Levels.World1.L01_ProductCategory
import Game.Levels.World1.L02_OpCategory
import Game.Levels.World1.L03_OverCategory
import Game.Levels.World1.L04_IsIsoId
import Game.Levels.World1.L05_IsIsoComp
import Game.Levels.World1.L06_IsoExt
import Game.Levels.World1.L07_IsIsoOfLROnly
import Game.Levels.World1.L08_CancelLeft
import Game.Levels.World1.L09_CancelRight

Game "YonedaGame"

World "World1"
Title "World 1: Categories"
Introduction "
A category is a generalization of an algebraic structure, consisting of objects, and morphisms or arrows between the objects which are usually functions. Usually, objects correspond to members of an algebraic structure like a group, and morphisms usually correspond to noteworthy functions between them, such as group homomorphisms between groups.

Formally, a category consists of four things (the data):
- A set (or class) of objects
- For each pair of objects X, Y, a set (or class) of morphisms from X to Y, called Hom(X, Y)
- For each object X, an identity morphism from X to X, called 1X
- For each triple of objects X, Y, Z, a function mapping Hom(X, Y) × Hom(Y, Z) to Hom(X, Z), telling us how to compose these two morphisms, called composition

It also contains three rules that must be satisfied (the axioms):
- Identity laws:
  - Composing the identity morphism from the left, it disappears
  - Composing the identity morphism from the right, it disappears
- Associativity: Using ∘ as the symbol for composition, (h ∘ g) ∘ f = h ∘ (g ∘ f)

Let's look at what this looks like in Lean:
```
class CategoryStruct (C : Type u) where
  Hom : C → C → Type v
  id : (X : C) → Hom X X
  comp : {X Y Z : C} → Hom X Y → Hom Y Z → Hom X Z
class Category (C : Type u) extends CategoryStruct C where
  id_comp : ∀ {X Y : C} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : C} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : C} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
      comp (comp f g) h = comp f (comp g h)
```
In Lean, there isn't really a notion of a set/class, we can instead use `Type u` as the underlying collection for the objects that make up the category.

Let's also look at some notation:
```
infixr:20 \" ⟶ \" => CategoryStruct.Hom
notation \"𝟙\" X:max => CategoryStruct.id X
infixr:80 \" ≫ \" => CategoryStruct.comp
```
This means `⟶` is used for morphisms, `𝟙` is used for identity morphisms, and `≫` is used for composition. We take the Lean MathLib convention for categories that composition be written left to right instead of right to left, so `g ∘ f` would be written as `f ≫ g` instead.

Just like how a set theorist may be quick to point out that a set need not be a collection of numbers or members from an algebraic structure, and that { ● } and { {}, 🍎, 🍏 } are a perfectly valid sets, we will also note that categories too aren't bound by these ideas and that for example, the \"walking morphism\" category ● → ● consisting of two objects and one morphism is a valid category just like any other.
"
