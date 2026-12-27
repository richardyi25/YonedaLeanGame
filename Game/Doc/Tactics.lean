import GameApi

/-- Close the goal by reflexivity (`rfl`). -/
TacticDoc rfl in "Basics" insert "rfl"

/-- Rewrite the goal (or, with `at h`, a hypothesis) using equalities. Use `←` to rewrite in the reverse direction. -/
TacticDoc rw in "Rewriting" insert "rw [$,]"

/-- Simplify the goal or a hypothesis using the `simp` set. `simp only [...]` restricts the rewrites to the listed lemmas. -/
TacticDoc simp in "Rewriting" insert "simp [$]"

/-- Simplify the goal definitionally. `dsimp only` avoids the ambient simp set. -/
TacticDoc dsimp in "Rewriting" insert "dsimp"

/-- Unfold a named definition in the goal, or `at h` in a hypothesis. -/
TacticDoc unfold in "Rewriting" insert "unfold $+"

/-- Close the goal using a term of the goal's type. -/
TacticDoc exact in "Basics" insert "exact $+"

/-- Apply a lemma or theorem to the goal, leaving its premises as new goals. -/
TacticDoc apply in "Basics" insert "apply $+"

/-- Introduce one or more hypotheses, including implicit binders and patterns. -/
TacticDoc intro in "Basics" insert "intro $+"

/-- Introduce all leading universal quantifiers and implications, giving them inaccessible names. -/
TacticDoc intros in "Basics" insert "intros"

/-- Introduce hypotheses and destruct them with patterns such as `⟨g, h₁, h₂⟩`. -/
TacticDoc rintro in "Basics" insert "rintro $+"

/-- Apply the first constructor of the goal type, splitting an `↔`, `∧`, `∃`, or structure goal as appropriate. -/
TacticDoc constructor in "Basics" insert "constructor"

/-- Apply a term with `?_` holes to the goal; remaining holes become new goals. -/
TacticDoc refine in "Basics" insert "refine $+"

/-- Provide a witness for an existential goal. This is shorthand for `refine ⟨witness, ?_⟩; try trivial`. -/
TacticDoc «exists» in "Basics" insert "exists $"

/-- Prove an auxiliary fact and add it to the context. -/
TacticDoc «have» in "Structuring" insert "have $_ : $+ := by $;"

/-- Write a chain of equalities or inequalities, with each step justified separately. -/
TacticDoc «calc» in "Structuring" insert "calc $+"

/-- Replace an equality goal `a = b` by `b = a`. -/
TacticDoc symm in "Basics" insert "symm"

/-- Eliminate a variable using a hypothesis of the form `x = t` or `t = x`. -/
TacticDoc subst in "Basics" insert "subst $+"

/-- Destruct a hypothesis into its constructors or components using patterns. -/
TacticDoc rcases in "Structuring" insert "rcases $ with $+"

/-- Destruct an existential or conjunction into named components. -/
TacticDoc obtain in "Structuring" insert "obtain $+"


/-- Case split on an inductive hypothesis or term. -/
TacticDoc cases in "Structuring" insert "cases $+"

/-- Split an equality goal using an `@[ext]` lemma. -/
TacticDoc ext in "Basics" insert "ext $+"

/-- Reduce an equality of functions to pointwise equality. -/
TacticDoc funext in "Basics" insert "funext $+"

/-- Close the goal if one of the hypotheses has the same type. -/
TacticDoc assumption in "Basics" insert "assumption"

/-- Try simple tactics such as `rfl`, `assumption`, and constructors to close the goal. -/
TacticDoc trivial in "Basics" insert "trivial"

/-- Replace the goal by a definitionally equal expression. -/
TacticDoc change in "Rewriting" insert "change $+"

/-- State the goal in a specified definitionally equal form. -/
TacticDoc «show» in "Rewriting" insert "show $+"

/-- Simplify the goal and/or a supplied term, then close the goal with it. -/
TacticDoc simpa in "Rewriting" insert "simpa [$] using $"

/-- Close the goal from contradictory hypotheses. -/
TacticDoc contradiction in "Basics" insert "contradiction"

/-- Rename inaccessible hypotheses created by tactics such as `intros`. -/
TacticDoc rename_i in "Basics" insert "rename_i $+"

/-- Run a tactic if it succeeds, without failing if it cannot apply. -/
TacticDoc «try» in "Combinators" insert "try $+"

/-- Apply a tactic repeatedly until it fails. -/
TacticDoc «repeat» in "Combinators" insert "repeat $+"

/-- Run a tactic on every current goal. -/
TacticDoc all_goals in "Combinators" insert "all_goals $+"

/-- Focus on a goal with the given case name. -/
TacticDoc case in "Structuring" insert "case $_ => $+"

/-- Introduce a local definition in the tactic state. -/
TacticDoc «let» in "Structuring" insert "let $+"

/-- Prove a goal by induction on an inductive value. -/
TacticDoc induction in "Structuring" insert "induction $+"
