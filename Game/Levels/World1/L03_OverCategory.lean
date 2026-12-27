import Game.Levels.World1.L02_OpCategory

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World1"
Level 3

Title "The slice over category"

Introduction "
There's another way to make a new category. If we consider a category `C` and fix an object `c` in the category, the slice over category, denoted `C/c` has:
- Objects are pairs `(X, f)` such that `f: X ⟶ c` is a morphism in `C`
- Morphisms from `f : X ⟶ c` to `g : Y ⟶ c` are arrows `h : X ⟶ Y` such that `h ≫ g = f` in `C`

$$
\\begin{array}{ccc}
X & \\xrightarrow{h} & Y \\\\ %
{\\scriptstyle f}\\searrow & & \\swarrow^{\\scriptstyle g} \\\\ %
& c &
\\end{array}
$$

Prove that this is indeed a category by showing the 3 axioms hold.
"

/-- Some more Lean tips for the first goal:
- This time after `intros X Y f` to bring the for-all into hypotheses, we have an equality again, so we can again use `ext` to reveal what we actually need to prove to show they are equal, followed by `dsimp only` to clean up the goal
-/
@[instance_reducible, instance]
Statement
    (preamble :=
      refine { Hom := fun X Y => { h : X.obj ⟶ Y.obj // h ≫ Y.hom = X.hom },
               id := fun X => ⟨𝟙 X.obj, by rw [Category.id_comp]⟩,
               comp := fun {X Y Z} f g =>
                 ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2, f.2]⟩,
               id_comp := ?_, comp_id := ?_, assoc := ?_ })
    (C : Type u) [hC : Category C] (c : C) :
    Category (Over C c) := by
  · intro X Y f
    apply Subtype.ext
    exact Category.id_comp f.1
  · intro X Y f
    apply Subtype.ext
    exact Category.comp_id f.1
  · intro W X Y Z f g h
    apply Subtype.ext
    exact Category.assoc f.1 g.1 h.1

Conclusion "
There's also the slice under category, denoted `c/C`, which has:
- Objects are pairs `(X, f)` such that `f : c ⟶ X` is a morphism in `C`
- Morphisms from `f : c ⟶ X` to `g : c ⟶ Y` are arrows `h : X ⟶ Y` with `f ≫ h = g` in `C`

$$
\\begin{array}{ccc}
& c & \\\\ %
{\\scriptstyle f}\\swarrow & & \\searrow^{\\scriptstyle g} \\\\ %
X & \\xrightarrow{h} & Y
\\end{array}
$$

We won't be proving this is a category since the proof proceeds in pretty much the same way.
"
