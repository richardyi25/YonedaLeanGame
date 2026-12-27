import Game.Levels.World1
import Game.Levels.World2
import Game.Levels.World3

Game "YonedaGame"

Title "Category Theory: Worlds 1–3"
Introduction "
Welcome to the Yoneda Lemma Game!

Category theory is a field of mathematics that vastly generalizes algebraic structures and the relationships between them. It focusses on what relationships exist between objects rather than what they do, unlocking deeper insights.

The goal for this game is to prove the Yoneda lemma, what some consider to be the fundamental theorem of the field. It essentially states that everything we need to know about an object can be learned instead by studying how it interacts with other objects.

There's a saying among mathematicians that there are no theorems in category theory, the implication being that there are only definitions. This is not really true, though it is true that this game will tend to be definition-heavy. As it comes up, we will be briefing you on how to unpack definitions so your main focus is fighting the theorems instead of Lean.

Most of these levels are from Basic Category Theory by Tom Leinster or Category Theory in Context by Emily Riehl. This game is ultimately a very brief survey of basic category theory concepts leading up to the Yoneda lemma, and is not a substitution for reading the books and doing exercises. For category theory in particular, much intuition can be gained only by seeing and drawing diagrams of definitions, theorem statements, and proofs.

AI Disclosure: An LLM was used to write theorems and exercises in Lean, write reference proofs, and convert from regular Lean files to this Lean game. A full playthrough was done by hand. All blurbs and other text (including this) are handwritten. Hints are all based on the playthrough solutions, the LLM reference proofs weren't used for anything other than making sure that the theorems are true.
"

Conclusion "
You have completed Worlds 1–3 of the category theory game.
"

Info "
Based on the World 1–3 exercises from Leinster's *Basic Category Theory*
and Riehl's *Category Theory in Context*, following the structure of the
`Yoneda` project's Worlds 1–3.

All tactics and supporting theorems are available from Level 1.
"

Languages "en"
CaptionShort "Categories, functors, and natural transformations in Lean 4"
CaptionLong "A three-world Lean 4 game covering categories, isomorphisms, functors, subcategories, comma categories, full and faithful functors, natural transformations, and equivalences of categories."

Settings

MakeGame
