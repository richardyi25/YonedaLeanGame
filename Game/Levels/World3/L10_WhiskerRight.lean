import Game.Levels.World3.L09_WhiskerLeft

Game "YonedaGame"

set_option warn.classDefReducibility false

open Yoneda

universe u v w x

World "World3"
Level 10

Title "Whiskering on the right"

Introduction "
If we instead replace the right-hand-side pair with a single functor `F: D ⥤ E`, we can horizontally compose them to get a natural transformation from `G ⋙ F` to `H ⋙ F`. This is called right whiskering.

$$
C \\,
\\begin{array}{c}
\\xrightarrow{\\hspace{0.75cm}G\\hspace{0.75cm}} \\\\ %
\\Downarrow\\ \\alpha \\\\ %
\\underset{H}{\\xrightarrow{\\hspace{0.75cm}\\phantom{H}\\hspace{0.75cm}}}
\\end{array}
\\, D \\,
\\begin{array}{c}
\\xrightarrow{\\hspace{0.75cm}F\\hspace{0.75cm}}
\\end{array}
\\, E
$$

Prove the naturality square for this natural transformation.
"

Statement
    (preamble :=
      refine { app := fun X => F.map (α.app X),
               naturality := ?_ })
    {C : Type u} {D : Type v} [Category C] [Category D]
    {E : Type w} [Category E] {G H : C ⥤ D} (α : NatTrans G H)
    (F : D ⥤ E) :
    NatTrans (G ⋙ F) (H ⋙ F) := by
  intro X Y f
  change F.map (G.map f) ≫ F.map (α.app Y)
      = F.map (α.app X) ≫ F.map (H.map f)
  rw [← F.map_comp (G.map f) (α.app Y), α.naturality f,
    F.map_comp (α.app X) (H.map f)]

def Yoneda.NatTrans.whiskerRight {C : Type u} {D : Type v} [Category C] [Category D]
    {E : Type w} [Category E] {G H : C ⥤ D} (α : NatTrans G H)
    (F : D ⥤ E) : NatTrans (G ⋙ F) (H ⋙ F) where
  app X := F.map (α.app X)
  naturality {X Y} f := by
    change F.map (G.map f) ≫ F.map (α.app Y)
        = F.map (α.app X) ≫ F.map (H.map f)
    rw [← F.map_comp (G.map f) (α.app Y), α.naturality f,
      F.map_comp (α.app X) (H.map f)]

NewDefinition Yoneda.NatTrans.whiskerRight
DisabledDefinition Yoneda.NatTrans.whiskerRight
