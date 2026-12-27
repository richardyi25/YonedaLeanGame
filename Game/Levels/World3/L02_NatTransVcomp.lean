import Game.Levels.World3.L01_NatTransId

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w x

World "World3"
Level 2

Title "Vertical composition of natural transformations"

Introduction "
Unlike with functors where there is only one way we can compose them, there are two types of composing natural transformations.

For functors `F`, `G`, `H` from categories `C` to `D`, the vertical composition of natural transformations `α` from `F` to `G` and `β` from `G` to `H` is defined by the family of maps component-wise with `α.app X ≫ β.app X`.

$$
C
\\begin{array}{c}
\\xrightarrow{\\hspace{0.75cm}F\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\alpha \\\\ %
\\xrightarrow{\\hspace{0.75cm}G\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\beta \\\\ %
\\underset{H}{\\xrightarrow{\\hspace{0.75cm}\\phantom{H}\\hspace{0.75cm}}}
\\end{array}
D
$$

Prove that the naturality square for vertical composition holds.
"

/-- You can type `\a` for `α`, `\b` for `β`, `\g` for `γ`, and so on.
-/
Statement
    (preamble :=
      refine { app := fun X => α.app X ≫ β.app X,
               naturality := ?_ })
    {C : Type u} {D : Type v} [Category C] [Category D]
    {F G H : C ⥤ D} (α : NatTrans F G) (β : NatTrans G H) :
    NatTrans F H := by
  intro X Y f
  calc
    F.map f ≫ (α.app Y ≫ β.app Y)
        = (F.map f ≫ α.app Y) ≫ β.app Y := by rw [← Category.assoc]
    _ = (α.app X ≫ G.map f) ≫ β.app Y := by rw [α.naturality f]
    _ = α.app X ≫ (G.map f ≫ β.app Y) := by rw [Category.assoc]
    _ = α.app X ≫ (β.app X ≫ H.map f) := by rw [β.naturality f]
    _ = (α.app X ≫ β.app X) ≫ H.map f := by rw [← Category.assoc]

def Yoneda.NatTrans.vcomp {C : Type u} {D : Type v} [Category C] [Category D]
    {F G H : C ⥤ D} (α : NatTrans F G) (β : NatTrans G H) : NatTrans F H where
  app X := α.app X ≫ β.app X
  naturality {X Y} f := by
    calc
      F.map f ≫ (α.app Y ≫ β.app Y)
          = (F.map f ≫ α.app Y) ≫ β.app Y := by rw [← Category.assoc]
      _ = (α.app X ≫ G.map f) ≫ β.app Y := by rw [α.naturality f]
      _ = α.app X ≫ (G.map f ≫ β.app Y) := by rw [Category.assoc]
      _ = α.app X ≫ (β.app X ≫ H.map f) := by rw [β.naturality f]
      _ = (α.app X ≫ β.app X) ≫ H.map f := by rw [← Category.assoc]

@[simp] theorem Yoneda.NatTrans.vcomp_app {C : Type u} {D : Type v} [Category C]
    [Category D] {F G H : C ⥤ D} (α : NatTrans F G) (β : NatTrans G H) (X : C) :
    (NatTrans.vcomp α β).app X = α.app X ≫ β.app X := rfl

NewTheorem Yoneda.NatTrans.vcomp_app
NewDefinition Yoneda.NatTrans.vcomp
DisabledDefinition Yoneda.NatTrans.vcomp
