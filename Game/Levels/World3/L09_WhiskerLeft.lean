import Game.Levels.World3.L08_Interchange

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w x

World "World3"
Level 9

Title "Whiskering a natural transformation with a functor"

Introduction "
If we replace the left-hand-side pair of functors and natutral transformation between them with a single functor `F: C ⥤ D`, we can still horizontally compose them to get
a natural transformation from `F ⋙ G` to `F ⋙ H`. This is called left whiskering.

$$
C \\,
\\begin{array}{c}
\\xrightarrow{\\hspace{0.75cm}F\\hspace{0.75cm}}
\\end{array}
\\, D \\,
\\begin{array}{c}
\\xrightarrow{\\hspace{0.75cm}G\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\alpha \\\\ %
\\underset{H}{\\xrightarrow{\\hspace{0.75cm}\\phantom{H}\\hspace{0.75cm}}}
\\end{array}
\\, E
$$

Prove the naturality square for this natural transformation.
"

Statement
    (preamble :=
      refine { app := fun X => α.app (F.obj X),
               naturality := ?_ })
    {C : Type u} {D : Type v} [Category C] [Category D]
    {E : Type w} [Category E] (F : C ⥤ D) {G H : D ⥤ E}
    (α : NatTrans G H) :
    NatTrans (F ⋙ G) (F ⋙ H) := by
  intro X Y f
  exact α.naturality (F.map f)

def Yoneda.NatTrans.whiskerLeft {C : Type u} {D : Type v} [Category C] [Category D]
    {E : Type w} [Category E] (F : C ⥤ D) {G H : D ⥤ E}
    (α : NatTrans G H) : NatTrans (F ⋙ G) (F ⋙ H) where
  app X := α.app (F.obj X)
  naturality {X Y} f := α.naturality (F.map f)

NewDefinition Yoneda.NatTrans.whiskerLeft
DisabledDefinition Yoneda.NatTrans.whiskerLeft
