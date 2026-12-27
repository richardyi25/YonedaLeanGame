import Game.Levels.World3.L10_WhiskerRight

Game "YonedaGame"

open Yoneda

universe u v w x

World "World3"
Level 11

Title "Naturality in two variables"

Introduction "
A functor whose domain is a product category, e.g. `F: (A × B) ⥤ C`, is called a bifunctor.

Consider functors `F G : (A × B) ⥤ C` and the data for the natural transformation `α` from `F` to `G`.

Prove that `α` satisfies the naturality square and is in fact a natural transformation if and only if `α` is natural in both `A` and `B`, i.e. the natural transformations formed by fixing the element in `B` and `A` respectively satisfy the naturality square.
"

Statement
    {A : Type u} {B : Type v} {C : Type w}
    [Category A] [Category B] [Category C]
    {F G : (A × B) ⥤ C}
    (α : (p : A × B) → F.obj p ⟶ G.obj p) :
    (∀ {p q : A × B} (f : p ⟶ q),
      F.map f ≫ α q = α p ≫ G.map f) ↔
    (∀ (a : A) {b b' : B} (f : b ⟶ b'),
      F.map (𝟙 a, f) ≫ α (a, b') = α (a, b) ≫ G.map (𝟙 a, f)) ∧
    (∀ (b : B) {a a' : A} (f : a ⟶ a'),
      F.map (f, 𝟙 b) ≫ α (a', b) = α (a, b) ≫ G.map (f, 𝟙 b)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b b' f
      exact h (p := (a, b)) (q := (a, b')) (𝟙 a, f)
    · intro b a a' f
      exact h (p := (a, b)) (q := (a', b)) (f, 𝟙 b)
  · rintro ⟨h_natB, h_natA⟩ p q f
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    let f1 : a ⟶ a' := f.1
    let f2 : b ⟶ b' := f.2
    let g1 : (a, b) ⟶ (a, b') := (𝟙 a, f2)
    let g2 : (a, b') ⟶ (a', b') := (f1, 𝟙 b')
    have hf : f = (f1, f2) := rfl
    have hsplit : f = g1 ≫ g2 := by
      rw [hf, prod_comp_eq]
      simp [g1, g2]
    have h1 : F.map g1 ≫ α (a, b') = α (a, b) ≫ G.map g1 := h_natB a f2
    have h2 : F.map g2 ≫ α (a', b') = α (a, b') ≫ G.map g2 := h_natA b' f1
    calc F.map f ≫ α (a', b')
        = F.map (g1 ≫ g2) ≫ α (a', b') := by rw [hsplit]
      _ = (F.map g1 ≫ F.map g2) ≫ α (a', b') := by rw [F.map_comp]
      _ = F.map g1 ≫ (F.map g2 ≫ α (a', b')) := by rw [Category.assoc]
      _ = F.map g1 ≫ (α (a, b') ≫ G.map g2) := by rw [h2]
      _ = (F.map g1 ≫ α (a, b')) ≫ G.map g2 := by rw [Category.assoc]
      _ = (α (a, b) ≫ G.map g1) ≫ G.map g2 := by rw [h1]
      _ = α (a, b) ≫ (G.map g1 ≫ G.map g2) := by rw [Category.assoc]
      _ = α (a, b) ≫ G.map (g1 ≫ g2) := by rw [G.map_comp]
      _ = α (a, b) ≫ G.map f := by rw [hsplit]

theorem Yoneda.NatTrans.naturality_prod_iff {A : Type u} {B : Type v} {C : Type w}
    [Category A] [Category B] [Category C]
    {F G : (A × B) ⥤ C}
    (α : (p : A × B) → F.obj p ⟶ G.obj p) :
    (∀ {p q : A × B} (f : p ⟶ q),
      F.map f ≫ α q = α p ≫ G.map f) ↔
    (∀ (a : A) {b b' : B} (f : b ⟶ b'),
      F.map (𝟙 a, f) ≫ α (a, b') = α (a, b) ≫ G.map (𝟙 a, f)) ∧
    (∀ (b : B) {a a' : A} (f : a ⟶ a'),
      F.map (f, 𝟙 b) ≫ α (a', b) = α (a, b) ≫ G.map (f, 𝟙 b)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b b' f
      exact h (p := (a, b)) (q := (a, b')) (𝟙 a, f)
    · intro b a a' f
      exact h (p := (a, b)) (q := (a', b)) (f, 𝟙 b)
  · rintro ⟨h_natB, h_natA⟩ p q f
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    let f1 : a ⟶ a' := f.1
    let f2 : b ⟶ b' := f.2
    let g1 : (a, b) ⟶ (a, b') := (𝟙 a, f2)
    let g2 : (a, b') ⟶ (a', b') := (f1, 𝟙 b')
    have hf : f = (f1, f2) := rfl
    have hsplit : f = g1 ≫ g2 := by
      rw [hf, prod_comp_eq]
      simp [g1, g2]
    have h1 : F.map g1 ≫ α (a, b') = α (a, b) ≫ G.map g1 := h_natB a f2
    have h2 : F.map g2 ≫ α (a', b') = α (a, b') ≫ G.map g2 := h_natA b' f1
    calc F.map f ≫ α (a', b')
        = F.map (g1 ≫ g2) ≫ α (a', b') := by rw [hsplit]
      _ = (F.map g1 ≫ F.map g2) ≫ α (a', b') := by rw [F.map_comp]
      _ = F.map g1 ≫ (F.map g2 ≫ α (a', b')) := by rw [Category.assoc]
      _ = F.map g1 ≫ (α (a, b') ≫ G.map g2) := by rw [h2]
      _ = (F.map g1 ≫ α (a, b')) ≫ G.map g2 := by rw [Category.assoc]
      _ = (α (a, b) ≫ G.map g1) ≫ G.map g2 := by rw [h1]
      _ = α (a, b) ≫ (G.map g1 ≫ G.map g2) := by rw [Category.assoc]
      _ = α (a, b) ≫ G.map (g1 ≫ g2) := by rw [G.map_comp]
      _ = α (a, b) ≫ G.map f := by rw [hsplit]

NewTheorem Yoneda.NatTrans.naturality_prod_iff
DisabledTheorem Yoneda.NatTrans.naturality_prod_iff
