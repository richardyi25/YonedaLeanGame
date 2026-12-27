import Game.Levels.World2.L03_FunctorComp

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w

World "World2"
Level 4

Title "Composition in the comma category"

Introduction "
Now that we have functors, we can define another way to make categories from others. Given categories `C`, `D`, and `E` with functors `F: D ⥤ C` and `G: E ⥤ C`, the comma category `F ↓ G` consists of
- Objects that are triples (d, e, f) where `d` is an object from `D`, `e` is an object from `E`, and `f: F.obj d ⟶ G.obj e` is a morphism in `C`
- Morphisms from `(d, e, f)` to `(d', e', f')` are pairs `(h : d ⟶ d', k : e ⟶ e')` satisfying `F.map h ≫ f' = f ≫ G.map k`

$$
\\begin{CD}
F(d) @>{F(h)}>> F(d') \\\\ %
@V{f}VV @VV{f'}V \\\\ %
G(e) @>{G(k)}>> G(e')
\\end{CD}
$$

Prove that composing two morphisms componentwise gives a valid morphism in `F ↓ G`.
"

/-- `f` and `g` are subset statements of the form `{ val // property }` representing values from `val` such that `property` is satisfied on them. You can uses `rcases` on these to decompose them into `val` and `property`.
-/
Statement {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    (F : D ⥤ C) (G : E ⥤ C) {X Y Z : Comma F G}
    (f : { h : (X.left ⟶ Y.left) × (X.right ⟶ Y.right) //
      F.map h.1 ≫ Y.hom = X.hom ≫ G.map h.2 })
    (g : { h : (Y.left ⟶ Z.left) × (Y.right ⟶ Z.right) //
      F.map h.1 ≫ Z.hom = Y.hom ≫ G.map h.2 }) :
    F.map (f.1.1 ≫ g.1.1) ≫ Z.hom = X.hom ≫ G.map (f.1.2 ≫ g.1.2) := by
  rw [Functor.map_comp]
  calc
    (F.map f.1.1 ≫ F.map g.1.1) ≫ Z.hom
        = F.map f.1.1 ≫ (F.map g.1.1 ≫ Z.hom) := by rw [Category.assoc]
    _ = F.map f.1.1 ≫ (Y.hom ≫ G.map g.1.2) := by rw [g.2]
    _ = (F.map f.1.1 ≫ Y.hom) ≫ G.map g.1.2 := by rw [Category.assoc]
    _ = (X.hom ≫ G.map f.1.2) ≫ G.map g.1.2 := by rw [f.2]
    _ = X.hom ≫ (G.map f.1.2 ≫ G.map g.1.2) := by rw [Category.assoc]
    _ = X.hom ≫ G.map (f.1.2 ≫ g.1.2) := by rw [G.map_comp]

theorem Yoneda.comma_comp_compat {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    (F : D ⥤ C) (G : E ⥤ C) {X Y Z : Comma F G}
    (f : { h : (X.left ⟶ Y.left) × (X.right ⟶ Y.right) //
      F.map h.1 ≫ Y.hom = X.hom ≫ G.map h.2 })
    (g : { h : (Y.left ⟶ Z.left) × (Y.right ⟶ Z.right) //
      F.map h.1 ≫ Z.hom = Y.hom ≫ G.map h.2 }) :
    F.map (f.1.1 ≫ g.1.1) ≫ Z.hom = X.hom ≫ G.map (f.1.2 ≫ g.1.2) := by
  rw [Functor.map_comp]
  calc
    (F.map f.1.1 ≫ F.map g.1.1) ≫ Z.hom
        = F.map f.1.1 ≫ (F.map g.1.1 ≫ Z.hom) := by rw [Category.assoc]
    _ = F.map f.1.1 ≫ (Y.hom ≫ G.map g.1.2) := by rw [g.2]
    _ = (F.map f.1.1 ≫ Y.hom) ≫ G.map g.1.2 := by rw [Category.assoc]
    _ = (X.hom ≫ G.map f.1.2) ≫ G.map g.1.2 := by rw [f.2]
    _ = X.hom ≫ (G.map f.1.2 ≫ G.map g.1.2) := by rw [Category.assoc]
    _ = X.hom ≫ G.map (f.1.2 ≫ g.1.2) := by rw [G.map_comp]

NewTheorem Yoneda.comma_comp_compat
DisabledTheorem Yoneda.comma_comp_compat
