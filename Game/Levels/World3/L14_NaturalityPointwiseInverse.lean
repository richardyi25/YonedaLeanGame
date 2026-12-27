import Game.Levels.World3.L13_ComponentIso

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 14

Title "The pointwise inverse of a natural transformation is natural"

Introduction "
This level is a lemma for the next level.

Given a natural transformation `α` from `F: C ⥤ D` to `G: C ⥤ D`, and the data `g` of another natural transformation, whose mappings are pointwise inverse with `α` for every `X` in `C`, show that `g` satisfies the naturality square of a natural transformation from `G` to `F`.
"

Statement
    {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G)
    (g : (X : C) → (G.obj X ⟶ F.obj X))
    (hg : ∀ X, α.app X ≫ g X = 𝟙 (F.obj X) ∧ g X ≫ α.app X = 𝟙 (G.obj X))
    {X Y : C} (f : X ⟶ Y) :
    G.map f ≫ g Y = g X ≫ F.map f := by
  obtain ⟨h1, h2⟩ := hg X
  obtain ⟨h3, h4⟩ := hg Y
  rcases α with ⟨Aapp, Anat_g⟩
  dsimp only at hg h1 h2 h3 h4
  let Anat := Anat_g f
  calc G.map f ≫ g Y
      = (g X ≫ Aapp X) ≫ G.map f ≫ g Y := by rw [h2, Category.id_comp]
    _ = g X ≫ (Aapp X ≫ G.map f) ≫ g Y := by simp only [Category.assoc]
    _ = g X ≫ (F.map f ≫ Aapp Y) ≫ g Y := by rw [← Anat]
    _ = g X ≫ F.map f := by rw [Category.assoc, h3, Category.comp_id]

theorem Yoneda.NatTrans.naturality_of_pointwise_inverse {C : Type u} {D : Type v}
    [Category C] [Category D]
    {F G : C ⥤ D} (α : NatTrans F G)
    (g : (X : C) → (G.obj X ⟶ F.obj X))
    (hg : ∀ X, α.app X ≫ g X = 𝟙 (F.obj X) ∧ g X ≫ α.app X = 𝟙 (G.obj X))
    {X Y : C} (f : X ⟶ Y) :
    G.map f ≫ g Y = g X ≫ F.map f := by
  obtain ⟨h1, h2⟩ := hg X
  obtain ⟨h3, h4⟩ := hg Y
  rcases α with ⟨Aapp, Anat_g⟩
  dsimp only at hg h1 h2 h3 h4
  let Anat := Anat_g f
  calc G.map f ≫ g Y
      = (g X ≫ Aapp X) ≫ G.map f ≫ g Y := by rw [h2, Category.id_comp]
    _ = g X ≫ (Aapp X ≫ G.map f) ≫ g Y := by simp only [Category.assoc]
    _ = g X ≫ (F.map f ≫ Aapp Y) ≫ g Y := by rw [← Anat]
    _ = g X ≫ F.map f := by rw [Category.assoc, h3, Category.comp_id]

NewTheorem Yoneda.NatTrans.naturality_of_pointwise_inverse
DisabledTheorem Yoneda.NatTrans.naturality_of_pointwise_inverse
