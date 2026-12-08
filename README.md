# The Pythagorean Theorem in Lean 4 (Explained for Humans)

A complete, self-contained Lean 4 proof of the Pythagorean theorem, its converse, and the classic four-triangle area dissection, written so anyone who knows high-school geometry can follow every step without prior experience in formal theorem proving.

## 1. Versions, Verification, and Zero-Axiom Guarantee

| Item | Details |
| :--- | :--- |
| **Lean version** | `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](lean-toolchain)) |
| **Mathlib version** | None required (pure Lean 4 core, zero external dependencies) |
| **Main proof file** | [`Pythagorean.lean`](Pythagorean.lean) |
| **Build system** | Lake ([`lakefile.toml`](lakefile.toml)) |
| **Check commands** | `lake build` or `lean Pythagorean.lean` |

### How to verify locally

Clone the repository and run either command (with [elan](https://github.com/leanprover/elan) installed, `lean-toolchain` selects Lean 4.36.0 automatically):

```bash
git clone https://github.com/zahabia0528/pythagorean-theorem-lean4.git
cd pythagorean-theorem-lean4
lake build
```

You can also check the single file directly without building a Lake package:

```bash
lean Pythagorean.lean
```

### Verified compiler and axiom output

```text
$ lean --version
Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

$ lake build
info: Pythagorean.lean:448:0: 'Pythagorean.pythagorean_vectors' does not depend on any axioms
info: Pythagorean.lean:449:0: 'Pythagorean.pythagorean_theorem' does not depend on any axioms
info: Pythagorean.lean:450:0: 'Pythagorean.pythagorean_converse' does not depend on any axioms
info: Pythagorean.lean:451:0: 'Pythagorean.pythagorean_iff' does not depend on any axioms
info: Pythagorean.lean:452:0: 'Pythagorean.bhaskara_dissection' does not depend on any axioms
Build completed successfully (4 jobs).

$ lean Pythagorean.lean
'Pythagorean.pythagorean_vectors' does not depend on any axioms
'Pythagorean.pythagorean_theorem' does not depend on any axioms
'Pythagorean.pythagorean_converse' does not depend on any axioms
'Pythagorean.pythagorean_iff' does not depend on any axioms
'Pythagorean.bhaskara_dissection' does not depend on any axioms
```

Every core theorem in [`Pythagorean.lean`](Pythagorean.lean) compiles with exit code `0`, zero warnings, zero `sorry`, and **zero axioms** (not even `propext`, `Classical.choice`, or `Quot.sound`).

---

## 2. Plain-English Walkthrough of the Proof (Mapped to the Lean Code)

### The geometric picture

Pick any three points `A`, `B`, and `C` in the 2D plane so that the corner at `B` is a right angle (90 degrees). Draw arrows (displacement vectors) along the sides:

```text
          C
         /|
        / |
  AC = /  | BC = v
 u + v/   |
     /    |
    /   __|
   A---|__| B
     AB = u
```

- Let `u = vec A B` be the arrow from `A` to `B`. Its squared length is `‖u‖² = distSq A B`.
- Let `v = vec B C` be the arrow from `B` to `C`. Its squared length is `‖v‖² = distSq B C`.
- Walking from `A` to `B` and then from `B` to `C` lands you at `C`, so the hypotenuse arrow `vec A C` equals `u + v`. Its squared length is `‖u + v‖² = distSq A C`.

We want to prove:

> If the legs meeting at `B` are perpendicular, then `distSq A C = distSq A B + distSq B C` (in familiar notation, $c^2 = a^2 + b^2$).

Notice that working with **squared** distances avoids square roots completely while capturing the exact same geometry. For example, a right triangle with legs `5` and `10` has hypotenuse $\sqrt{125}$ (an irrational number), yet $5^2 + 10^2 = 25 + 100 = 125$ is exact.

### Why we start with `CommRing` (Section 1 of `Pythagorean.lean`)

Instead of limiting coordinates to whole numbers (`Int`), Section 1 defines `class CommRing R`: a checklist of the everyday arithmetic rules shared by integers, fractions (rational numbers), and real numbers (associativity, commutativity, zero, negation, subtraction, and distributivity).

By proving our geometric theorems for any `CommRing R`, one proof covers the integer grid, rational coordinates, and the full real Euclidean plane at the same time.

Section 1 then derives standard high-school algebra shortcuts directly from those rules (so nothing is assumed without proof):
- `right_distrib`: `(a + b) * c = a * c + b * c`
- `add_cancel_left` and `add_cancel_right`: if `a + b = a + c`, then `b = c`
- `neg_sub`: `-(a - b) = b - a`
- `sub_add_sub_cancel`: `(b - a) + (c - b) = c - a` (the middle coordinate `b` cancels out!)
- `add_add_add_comm`: `(a + b) + (c + d) = (a + c) + (b + d)` (regrouping four summed terms)

### Step-by-step mapping from geometry to Lean

#### Step 1: Define points, vectors, distance, and right angles (Section 2)

| High-school geometry concept | Lean definition in `Pythagorean.lean` | Formula |
| :--- | :--- | :--- |
| Point in the plane | `structure Point2D R` | `(x, y)` |
| Displacement arrow | `structure Vec2D R` | `(dx, dy)` |
| Arrow from `P` to `Q` | `def vec P Q` | `(Q.x - P.x, Q.y - P.y)` |
| Adding arrows tip-to-tail | `def Vec2D.add u v` | `(u.dx + v.dx, u.dy + v.dy)` |
| Reversing an arrow | `def Vec2D.neg u` | `(-u.dx, -u.dy)` |
| Dot product | `def dot u v` | `u.dx * v.dx + u.dy * v.dy` |
| Squared length of arrow `u` | `def normSq u` | `dot u u` (`dx² + dy²`) |
| Squared distance from `P` to `Q` | `def distSq P Q` | `normSq (vec P Q)` (`(Q.x - P.x)² + (Q.y - P.y)²`) |
| Two arrows at 90 degrees | `def Perp u v` | `dot u v = 0` |
| Right angle at vertex `B` | `def RightAngleAt A B C` | `Perp (vec B A) (vec B C)` |

Why does `dot u v = 0` mean "perpendicular"? In coordinate geometry, `u · v = ‖u‖ ‖v‖ cos(θ)`. When the angle `θ` between two arrows is 90 degrees, `cos(90°) = 0`, so `u · v = 0`. For instance, a horizontal arrow `(3, 0)` and a vertical arrow `(0, 4)` have dot product `3 * 0 + 0 * 4 = 0`. Even for a tilted right angle like `(-4, -3)` and `(-6, 8)`, the dot product is `(-4) * (-6) + (-3) * 8 = 24 - 24 = 0`.

#### Step 2: Tip-to-tail vector decomposition (`vec_add_decomp`, Section 3)

```lean
theorem vec_add_decomp (A B C : Point2D R) :
    (vec A B).add (vec B C) = vec A C := by
  simp only [vec, Vec2D.add]
  rw [sub_add_sub_cancel A.x B.x C.x, sub_add_sub_cancel A.y B.y C.y]
```

- `simp only [vec, Vec2D.add]` expands the x-component to `(B.x - A.x) + (C.x - B.x)` and the y-component to `(B.y - A.y) + (C.y - B.y)`.
- `rw [sub_add_sub_cancel ...]` cancels `B.x` and `B.y`, leaving `(C.x - A.x, C.y - A.y)`, which is `vec A C`.

#### Step 3: Basic dot-product algebra (`dot_comm`, `dot_add_left`, `dot_add_right`, Section 3)

Just like multiplying ordinary sums with FOIL, the dot product is symmetric (`u · v = v · u`) and distributes over vector addition:
- `(u + v) · w = u · w + v · w` (`dot_add_left`)
- `u · (v + w) = u · v + u · w` (`dot_add_right`)

Each proof simply writes out the `dx` and `dy` components, applies distributivity (`right_distrib`), and regroups terms (`add_add_add_comm`).

#### Step 4: Expand `‖u + v‖²` using FOIL (`normSq_add`, Section 3)

This is the algebraic engine of the entire proof (the vector form of the Law of Cosines):

```lean
theorem normSq_add (u v : Vec2D R) :
    normSq (u.add v) = normSq u + normSq v + (dot u v + dot u v) := by
  calc normSq (u.add v)
      = dot (u.add v) (u.add v)                       := rfl
    _ = dot u (u.add v) + dot v (u.add v)             := dot_add_left u v (u.add v)
    _ = (dot u u + dot u v) + (dot v u + dot v v)     := by rw [dot_add_right, dot_add_right]
    _ = (dot u u + dot u v) + (dot u v + dot v v)     := by rw [dot_comm v u]
    _ = (dot u u + dot u v) + (dot v v + dot u v)     := by rw [CommRing.add_comm (dot u v) (dot v v)]
    _ = (dot u u + dot v v) + (dot u v + dot u v)     :=
          add_add_add_comm (dot u u) (dot u v) (dot v v) (dot u v)
    _ = normSq u + normSq v + (dot u v + dot u v)     := rfl
```

Read this `calc` block from top to bottom just like a blackboard derivation:
1. By definition (`rfl`), `‖u + v‖²` means `(u + v) · (u + v)`.
2. Distribute on the left: `u · (u + v) + v · (u + v)`.
3. Distribute on the right twice: `(u · u + u · v) + (v · u + v · v)`.
4. Flip `v · u` to `u · v` using symmetry (`dot_comm`).
5. Swap and regroup the four terms so the two squared norms sit together and the two cross terms sit together: `(u · u + v · v) + (u · v + u · v)`.
6. Rewrite `u · u` as `normSq u` and `v · v` as `normSq v`.

In plain algebra, this says: `‖u + v‖² = ‖u‖² + ‖v‖² + 2(u · v)`.

#### Step 5: Plug in the right angle (`pythagorean_vectors`, Section 4)

```lean
theorem pythagorean_vectors (u v : Vec2D R) (h : Perp u v) :
    normSq (u.add v) = normSq u + normSq v := by
  change dot u v = 0 at h
  calc normSq (u.add v)
      = normSq u + normSq v + (dot u v + dot u v) := normSq_add u v
    _ = normSq u + normSq v + (0 + 0)             := by rw [h]
    _ = normSq u + normSq v + 0                   := by rw [CommRing.add_zero]
    _ = normSq u + normSq v                       := CommRing.add_zero (normSq u + normSq v)
```

Because `u` and `v` are perpendicular, the cross term `dot u v` is `0`. Substituting `h : dot u v = 0` turns `dot u v + dot u v` into `0 + 0 = 0`, leaving `normSq (u.add v) = normSq u + normSq v`.

#### Step 6: Finish the triangle theorem (`pythagorean_theorem`, Section 4)

```lean
theorem pythagorean_theorem (A B C : Point2D R) (h : RightAngleAt A B C) :
    distSq A C = distSq A B + distSq B C := by
  have hperp : Perp (vec A B) (vec B C) := by
    rw [vec_rev A B]
    exact perp_neg_left h
  calc distSq A C
      = normSq (vec A C)                      := rfl
    _ = normSq ((vec A B).add (vec B C))      := by rw [← vec_add_decomp A B C]
    _ = normSq (vec A B) + normSq (vec B C)   := pythagorean_vectors (vec A B) (vec B C) hperp
    _ = distSq A B + distSq B C               := rfl
```

Two crisp geometric moves complete the coordinate-plane theorem:
1. Our hypothesis `RightAngleAt A B C` says the two legs leaving vertex `B` (`vec B A` and `vec B C`) are perpendicular. Reversing `vec B A` into `vec A B` only flips its sign (`vec_rev`), and `-0 = 0` (`perp_neg_left`), so `vec A B` and `vec B C` are also perpendicular.
2. Replace `vec A C` with `vec A B + vec B C` (`vec_add_decomp`) and apply `pythagorean_vectors`. Done!

#### Step 7: The converse (`pythagorean_converse` and `pythagorean_iff`, Section 5)

What if we only know the side lengths satisfy `distSq A C = distSq A B + distSq B C`, and we want to prove the corner at `B` is 90 degrees?

Running the exact same `normSq_add` expansion in reverse gives:

```text
distSq A B + distSq B C + (dot (vec A B) (vec B C) + dot (vec A B) (vec B C))
  = distSq A B + distSq B C + 0
```

Canceling `distSq A B + distSq B C` from both sides (`add_cancel_left`) leaves `2 * (AB · BC) = 0`. As long as doubling a nonzero number never yields zero (`no_two_torsion`, true in integers, rationals, and reals), we conclude `AB · BC = 0`, and flipping `AB` back to `BA` proves `RightAngleAt A B C`. Combining both directions yields the full equivalence `pythagorean_iff`.

#### Step 8: Connection to the classic square dissection (`bhaskara_dissection`, Section 6)

Many people first learn the Pythagorean theorem by arranging four identical right triangles (legs `a`, `b`, hypotenuse `c`) inside a square of side `a + b`:

```text
   +-------a-------+---b---+
   |             / |       |
   b          c/   |       a
   |         /     |       |
   +       /  c²   |       +
   |     /        /        |
   a   /        /c         b
   | /        /            |
   +---b---+-------a-------+
```

- Area counted as one big square: `(a + b)² = a² + b² + 2ab`.
- Area counted as the tilted inner square plus four triangles of area `ab / 2` each: `c² + 4(ab / 2) = c² + 2ab`.

Setting those two expressions equal and canceling `2ab` from both sides (`add_cancel_right`) proves `c² = a² + b²`. Section 6 formalizes this exact cancellation step in `bhaskara_dissection`.

#### Step 9: Concrete verified examples (Section 7)

Section 7 instantiates `CommRing Int` and checks three concrete triangles:
1. The classic **3-4-5** triangle: `A = (0, 0)`, `B = (3, 0)`, `C = (3, 4)`.
2. A **tilted (rotated)** right triangle: `A = (1, 1)`, `B = (5, 4)`, `C = (-1, 12)`. Neither leg aligns with the x- or y-axis (legs are `(4, 3)` of length 5 and `(-6, 8)` of length 10), and the hypotenuse has irrational length $\sqrt{125}$, yet `distSq A C = 125 = 25 + 100`.
3. The **converse** on a **5-12-13** triangle: `A = (0, 0)`, `B = (5, 0)`, `C = (5, 12)`, proving `RightAngleAt A B C` purely from `13² = 5² + 12²`.

---

## 3. A Beginner's Guide to How Lean 4 Works

### What is a proof assistant?

A **proof assistant** (also called an interactive theorem prover) is a programming language and checker designed for writing mathematical definitions, theorems, and proofs that a computer verifies down to the smallest logical rule.

Unlike a calculator or a unit test, Lean does not just check a handful of sample triangles like 3-4-5 and 5-12-13. It checks a **universal logical argument** covering infinitely many triangles at once. Unlike a computer algebra system (such as Mathematica or SymPy), which can occasionally miss edge cases like division by zero, Lean forces every side condition (such as `no_two_torsion` in our converse theorem) to be stated explicitly and discharged before the proof is accepted.

### Types and propositions (Propositions as Types)

Lean is built on **dependent type theory**, where the same mechanism handles both programming data and mathematical logic. This idea is known as the **Curry-Howard correspondence**:

| Programming world | Logic / Math world | Example in `Pythagorean.lean` |
| :--- | :--- | :--- |
| Type (`Int`, `Point2D R`) | Proposition / Theorem statement (`Prop`) | `distSq A C = distSq A B + distSq B C` |
| Value of that type (`42 : Int`) | Proof of that proposition | The proof body of `pythagorean_theorem` |
| Function `A -> B` | Implication "if `A`, then `B`" | `(h : RightAngleAt A B C) -> distSq A C = ...` |
| Pair `(a, b)` of type `A × B` | Conjunction "`A` and `B`" (`∧`) / `↔` | `⟨pythagorean_converse ..., pythagorean_theorem ...⟩` |

Read a theorem signature in Lean just like a function signature:

```lean
theorem pythagorean_theorem (A B C : Point2D R) (h : RightAngleAt A B C) :
    distSq A C = distSq A B + distSq B C
```

This literally asks: *"Given points `A`, `B`, `C` and a proof `h` that the angle at `B` is 90 degrees, construct and return a value whose type is the equality `distSq A C = distSq A B + distSq B C`."* If the code type-checks without `sorry`, a valid proof exists.

### Tactics and the goal state

Writing raw proof terms by hand for long derivations is tedious, so Lean offers **tactic mode** (entered with the keyword `by`). In tactic mode, Lean tracks a live **proof state** showing what you currently know (hypotheses above the `⊢` symbol) and what remains to be proved (the goal below `⊢`).

For example, inside `pythagorean_vectors`, right after `change dot u v = 0 at h`, the state looks like:

```text
R : Type
inst : CommRing R
u v : Vec2D R
h : dot u v = 0
⊢ normSq (u.add v) = normSq u + normSq v
```

Each tactic transforms that goal state until no goals remain:
- `calc`: chains together a sequence of equalities `a = b`, `_ = c`, `_ = d`, asking for a justification on each line.
- `rw [h]`: rewrites the left-hand side of an equation `h` into its right-hand side (`rw [← h]` rewrites right-to-left).
- `apply thm`: works backward from the goal by matching the conclusion of `thm`, leaving `thm`'s premises as new subgoals.
- `exact e`: closes the current goal directly with a term `e` of the exact required type.
- `simp only [...]`: unfolds and simplifies using only the listed definitions.
- `rfl`: closes an equality `x = y` when both sides reduce to the exact same expression by definition.
- `have name : P := ...`: introduces a named intermediate fact (a local lemma) inside a proof.
- `omega`: solves linear integer arithmetic facts (used in our concrete `Int` helper `int_no_two_torsion`).

### The trusted kernel

A natural question is: *"How do we know a buggy tactic (or an AI writing tactics) did not cheat?"*

Lean follows the **de Bruijn criterion** by splitting the system into two parts:
1. **Elaborator and tactics (untrusted, large):** Parses syntax, runs tactics like `rw`, `simp`, or `omega`, and searches for a proof. Tactics can be arbitrarily complex, because their output is never trusted on faith.
2. **The kernel (trusted, small):** Every tactic must ultimately produce an explicit, low-level proof term. When a theorem finishes, that term is handed to Lean's small, independent C++ kernel, which checks every single inference against the foundational rules of dependent type theory.

If a tactic generates an invalid step, the kernel rejects it. Even if someone writes `sorry` (a placeholder axiom that skips a proof), `#print axioms` immediately exposes `sorryAx` so anyone auditing the file can catch it in one second.

### What is Mathlib?

**Mathlib** (`mathlib4`) is Lean's unified, open-source library of formalized mathematics, maintained by hundreds of mathematicians worldwide. It contains over a million lines of interconnected definitions and theorems spanning linear algebra, real and complex analysis, topology, measure theory, algebraic geometry, number theory, and Euclidean geometry.

In Mathlib, the Pythagorean theorem already exists for general real inner-product spaces as `EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two` (in `Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle`).

For this project, we deliberately built the proof directly on **core Lean 4 with zero external dependencies** rather than wrapping Mathlib's theorem. That way:
1. Every algebraic and geometric step is completely transparent in a single self-contained file.
2. Anyone can clone and compile the proof directly with `lake build` or `lean Pythagorean.lean` without downloading gigabytes of compiled Mathlib caches.

---

## 4. Where Lean Is Used Beyond Textbook Geometry

Proving the Pythagorean theorem is a warm-up, but the exact same Lean kernel now checks research-level mathematics, production software, cryptographic circuits, and AI-generated proofs:

- **Research mathematics formalization:** Mathematicians use Lean to verify intricate modern results where human refereeing is hardest. Landmark examples include Peter Scholze's **Liquid Tensor Experiment** (confirming a subtle technical theorem in condensed mathematics), the collaborative formalization of the **Polynomial Freiman-Ruzsa (PFR) conjecture** within weeks of the paper appearing, and the ongoing community project to formalize **Fermat's Last Theorem** in Lean 4.
- **Software and hardware verification:** Because Lean 4 is both a proof assistant and an efficient compiled functional language, engineers model real systems and prove invariants about them. A prominent production example is **AWS Cedar**, Amazon's open-source authorization policy language, whose formal semantics, validator soundness, and equivalence checks are written and proved in Lean 4. Lean is also increasingly used to verify distributed protocols, compiler passes, and hardware/RTL circuit designs.
- **Cryptography:** Modern zero-knowledge proof systems (zk-SNARKs and STARKs) rely on delicate polynomial and finite-field identities where a single missing constraint allows an attacker to forge proofs. Research groups and security teams use Lean 4 to formalize arithmetic circuits, cryptographic primitives, and soundness theorems so protocol bugs are caught mathematically before deployment.
- **AI theorem proving:** Large language models struggle with multi-step formal reasoning when there is no ground-truth check, because one hallucinated step invalidates an entire argument. Lean provides an exact, machine-checkable reward signal. Systems like Google DeepMind's **AlphaProof** (which achieved silver-medal performance on IMO 2024 problems) and open-source neuro-symbolic provers pair neural search with Lean's kernel, rejecting every flawed step automatically and training on verified proofs.
- **Teaching mathematics:** Tools like Kevin Buzzard's **Natural Number Game** and university proof-writing courses use Lean to teach students how to construct rigorous proofs. Instead of waiting a week for a grader to circle a logical gap on paper, students get immediate, unambiguous feedback on every line.
