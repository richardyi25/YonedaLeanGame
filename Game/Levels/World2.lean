import Game.Levels.World2.L01_FirstProjection
import Game.Levels.World2.L02_SecondProjection
import Game.Levels.World2.L03_FunctorComp
import Game.Levels.World2.L04_CommaCompCompat
import Game.Levels.World2.L05_CommaCategory
import Game.Levels.World2.L06_MapIso
import Game.Levels.World2.L07_IdFullAndFaithful
import Game.Levels.World2.L08_FullComp
import Game.Levels.World2.L09_FaithfulComp
import Game.Levels.World2.L10_FaithfulOfComp
import Game.Levels.World2.L11_ReflectIso

Game "YonedaGame"

World "World2"
Title "World 2: Functors"
Introduction "
So far we've only been examining relationships between objects within one category.

Let's introduce the functor. A functor is a map from one category to another, For a functor `F` from categories `C` to `D`, it is made of two pieces of data:
- A function `obj` from the objects of `C` to the objects of `D`
There are two axioms that must be satisfied:
- A function `map` from the morphisms `f: X ⟶ Y` of `C` to the morphisms `g: obj X ⟶ obj Y` in `D`

There are two axioms that must be satisfied:
- `map` must map identity morphisms in `C` to the corresponding identity morphism in `D`
- For morphisms `f` and `g` in `C`, `map` must satisfy `map (f ≫ g) = map f ≫ map g`

Let's look at this in Lean:
```
structure Functor (C : Type u) [Category C] (D : Type v) [Category D] where
  obj : C → D
  map : {X Y : C} → (X ⟶ Y) → (obj X ⟶ obj Y)
  map_id : ∀ X : C, map (𝟙 X) = 𝟙 (obj X)
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    map (f ≫ g) = map f ≫ map g
```

In real life, we consider `obj` and `map` to be the same function `F` that sends objects to objects and morphisms to morphisms, but in Lean, we will be treating them as two distinct functions `F.obj` and `F.map` that are part of `F`.

Some concrete example of functors are:
- Forgetful functors that whose `obj` and `map` are just identity functions, but map from a category with more structure to one with less. For example, the forgetful functor from the category of groups to the category of sets maps each group to its underlying set, forgetting that it is a group, and maps each group homomorphism to is underlying function, forgetting that it is a group homomorphism
  - Similar forgetful functors exist for the category of rings, topological spaces, monoids, etc. to the category of sets
  - A forgetful functor need not forget all of its structure, there is a functor from the category of abelian groups to the category of groups that just forgets that the groups are required to be abelian
- Powerset functors from the category of sets to itself, sending each set to its powerset and each function `f: S ⟶ T` between sets to a function `g: P(S) ⟶ P(T)` such that `g(A) = {f(x) | x ∈ A}` for `A ⊆ S`
"
