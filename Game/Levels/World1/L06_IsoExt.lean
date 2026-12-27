import Game.Levels.World1.L05_IsIsoComp

Game "YonedaGame"

open Yoneda

universe u v w

World "World1"
Level 6

Title "Extensionality and uniqueness of inverses"

Introduction "
Prove that two isomorphisms with the same forward arrow are equal and that their inverses are equal.

There are a couple of ways to do various parts of this proof. Without spoiling too much, here are some general pieces of Lean advice:

If a hypothesis looks ugly, especially when it has the form e.g. `{ hom := f, ... }.hom = { hom := f', ... }.hom`, you can use `dsimp only at h` where `h` is the ugly-looking hypothesis. You can use `dsimp only` in multiple hypotheses at once, e.g. using `dsimp only at h1 h2`, and also you can include the goal in this list, e.g. `dsimp only at h1 h2 ⊢`. You can type `⊢` with `\\|-` or `\\goal`. Most tactics have an `at h` form.

You can introduce objects through the syntax `let obj : type := def` (the `: type` is optional and Lean can sometimes infer it), and introduce hypotheses through the syntax `have h : type := def` (the `: type` is also optional here). In particular, since we're not using MathLib, so there's no `apply h2 at h1` tactic, so you can instead do `have h3 := h2 h1`.

If you have a hypothesis of a form `a = b`, you can use `congrArg` to obtain a hypothesis of the form `f a = f b`. For example, if `h: a = b` and you want a hypothesis `h2: a ≫ c = b ≫ c`, then your choice of `f` would be `(fun x => x ≫ c)` and you can do `have h2 := by apply congrArg (fun x => x ≫ c) h`.
"

Statement {C : Type u} [Category C] {X Y : C} {e₁ e₂ : X ≅ Y}
    (h : e₁.hom = e₂.hom) : e₁ = e₂ ∧ e₁.inv = e₂.inv := by
  have heq : e₁ = e₂ := by
    rcases e₁ with ⟨ f, g, i1, i2 ⟩
    rcases e₂ with ⟨ f', g', i3, i4 ⟩
    dsimp only at h
    rw [Iso.mk.injEq]
    apply And.intro
    . exact h
    . subst h
      have h2 := by apply congrArg (λ x => x ≫ g) i4
      rw [Category.assoc] at h2
      rw [i1] at h2
      rw [Category.comp_id] at h2
      rw [Category.id_comp] at h2
      symm at h2
      exact h2
  exact ⟨heq, congrArg Iso.inv heq⟩

theorem Yoneda.Iso.ext_inv {C : Type u} [Category C] {X Y : C} {e₁ e₂ : X ≅ Y}
    (h : e₁.hom = e₂.hom) : e₁ = e₂ ∧ e₁.inv = e₂.inv := by
  have heq : e₁ = e₂ := by
    rcases e₁ with ⟨ f, g, i1, i2 ⟩
    rcases e₂ with ⟨ f', g', i3, i4 ⟩
    dsimp only at h
    rw [Iso.mk.injEq]
    apply And.intro
    . exact h
    . subst h
      have h2 := by apply congrArg (λ x => x ≫ g) i4
      rw [Category.assoc] at h2
      rw [i1] at h2
      rw [Category.comp_id] at h2
      rw [Category.id_comp] at h2
      symm at h2
      exact h2
  exact ⟨heq, congrArg Iso.inv heq⟩

@[ext]
theorem Yoneda.Iso.ext {C : Type u} [Category C] {X Y : C} {e₁ e₂ : X ≅ Y}
    (h : e₁.hom = e₂.hom) : e₁ = e₂ := (Yoneda.Iso.ext_inv h).1

NewTheorem Yoneda.Iso.ext_inv Yoneda.Iso.ext
DisabledTheorem Yoneda.Iso.ext_inv Yoneda.Iso.ext
