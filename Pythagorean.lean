/-!
# The Pythagorean Theorem in Lean 4

A self-contained, zero-dependency Lean 4 formalization of the Pythagorean theorem
in the 2D Euclidean plane, together with:
1. The vector form (`pythagorean_vectors`)
2. The coordinate-plane right-triangle form (`pythagorean_theorem`)
3. The converse (`pythagorean_converse`) and full equivalence (`pythagorean_iff`)
4. The classical 4-triangle square-dissection proof (`bhaskara_dissection`)
5. Concrete verified examples (3-4-5, tilted right triangle, and converse on 5-12-13)

Every proof is built step by step from elementary commutative-ring axioms with no
external libraries (no Mathlib required), no `sorry`, and no custom axioms.
-/

namespace Pythagorean

/-!
## 1. Number System (Commutative Ring)

In geometry, point coordinates live in a number system supporting addition,
subtraction, negation, and multiplication (such as the integers, rational numbers,
or real numbers). Capturing these familiar arithmetic rules once in `CommRing`
means our geometric theorems automatically hold over all of them.
-/

class CommRing (R : Type) extends Add R, Sub R, Mul R, Neg R, OfNat R 0 where
  one            : R
  add_assoc      : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm       : ∀ a b : R, a + b = b + a
  add_zero       : ∀ a : R, a + 0 = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_assoc      : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm       : ∀ a b : R, a * b = b * a
  mul_one        : ∀ a : R, a * one = a
  left_distrib   : ∀ a b c : R, a * (b + c) = a * b + a * c

section RingHelpers

variable {R : Type} [CommRing R]

theorem zero_add (a : R) : 0 + a = a := by
  rw [CommRing.add_comm, CommRing.add_zero]

theorem neg_add_cancel (a : R) : (-a) + a = 0 := by
  rw [CommRing.add_comm, CommRing.add_neg_cancel]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  calc (a + b) * c
      = c * (a + b)     := CommRing.mul_comm (a + b) c
    _ = c * a + c * b   := CommRing.left_distrib c a b
    _ = a * c + b * c   := by rw [CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_cancel_left {a b c : R} (h : a + b = a + c) : b = c := by
  calc b
      = 0 + b           := (zero_add b).symm
    _ = ((-a) + a) + b  := by rw [neg_add_cancel]
    _ = (-a) + (a + b)  := CommRing.add_assoc (-a) a b
    _ = (-a) + (a + c)  := by rw [h]
    _ = ((-a) + a) + c  := (CommRing.add_assoc (-a) a c).symm
    _ = 0 + c           := by rw [neg_add_cancel]
    _ = c               := zero_add c

theorem add_cancel_right {a b c : R} (h : a + c = b + c) : a = b := by
  apply add_cancel_left (a := c)
  rw [CommRing.add_comm c a, CommRing.add_comm c b]
  exact h

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    calc a * 0 + a * 0
        = a * (0 + 0) := (CommRing.left_distrib a 0 0).symm
      _ = a * 0       := by rw [CommRing.add_zero]
      _ = a * 0 + 0   := (CommRing.add_zero (a * 0)).symm
  exact add_cancel_left h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [CommRing.mul_comm, mul_zero]

theorem neg_zero : -(0 : R) = 0 := by
  have h : (0 : R) + (-(0 : R)) = 0 + 0 := by
    rw [CommRing.add_neg_cancel, CommRing.add_zero]
  exact add_cancel_left h

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  have h' : a + (-a) = a + b := by
    rw [CommRing.add_neg_cancel, h]
  exact add_cancel_left h'

theorem neg_neg (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := CommRing.add_assoc a b ((-a) + (-b))
    _ = a + (((-a) + (-b)) + b) := by rw [CommRing.add_comm b ((-a) + (-b))]
    _ = a + ((-a) + ((-b) + b)) := by rw [CommRing.add_assoc (-a) (-b) b]
    _ = a + ((-a) + 0)          := by rw [neg_add_cancel]
    _ = a + (-a)                := by rw [CommRing.add_zero]
    _ = 0                       := CommRing.add_neg_cancel a

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc a * b + (-a) * b
      = (a + (-a)) * b := (right_distrib a (-a) b).symm
    _ = 0 * b          := by rw [CommRing.add_neg_cancel]
    _ = 0              := zero_mul b

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  calc a * (-b)
      = (-b) * a   := CommRing.mul_comm a (-b)
    _ = -(b * a)   := neg_mul b a
    _ = -(a * b)   := by rw [CommRing.mul_comm b a]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  calc (-a) * (-b)
      = -(a * (-b))  := neg_mul a (-b)
    _ = -(-(a * b))  := by rw [mul_neg]
    _ = a * b        := neg_neg (a * b)

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  apply neg_eq_of_add_eq_zero
  calc (a - b) + (b - a)
      = (a + (-b)) + (b + (-a)) := by rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
    _ = a + ((-b) + (b + (-a))) := CommRing.add_assoc a (-b) (b + (-a))
    _ = a + (((-b) + b) + (-a)) := by rw [← CommRing.add_assoc (-b) b (-a)]
    _ = a + (0 + (-a))          := by rw [neg_add_cancel]
    _ = a + (-a)                := by rw [zero_add]
    _ = 0                       := CommRing.add_neg_cancel a

/-- Telescoping subtraction: walking from `a` to `b` and then `b` to `c` equals `c - a`. -/
theorem sub_add_sub_cancel (a b c : R) : (b - a) + (c - b) = c - a := by
  calc (b - a) + (c - b)
      = (c - b) + (b - a)       := CommRing.add_comm (b - a) (c - b)
    _ = (c + (-b)) + (b + (-a)) := by rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
    _ = c + ((-b) + (b + (-a))) := CommRing.add_assoc c (-b) (b + (-a))
    _ = c + (((-b) + b) + (-a)) := by rw [← CommRing.add_assoc (-b) b (-a)]
    _ = c + (0 + (-a))          := by rw [neg_add_cancel]
    _ = c + (-a)                := by rw [zero_add]
    _ = c - a                   := (CommRing.sub_eq_add_neg c a).symm

/-- Reordering four summed terms: `(a + b) + (c + d) = (a + c) + (b + d)`. -/
theorem add_add_add_comm (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d)
      = a + (b + (c + d)) := CommRing.add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← CommRing.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [CommRing.add_comm b c]
    _ = a + (c + (b + d)) := by rw [CommRing.add_assoc c b d]
    _ = (a + c) + (b + d) := (CommRing.add_assoc a c (b + d)).symm

end RingHelpers

/-!
## 2. Points, Vectors, Dot Product, and Right Angles in the 2D Plane
-/

/-- A point in the 2D Euclidean plane with coordinates `(x, y)`. -/
structure Point2D (R : Type) where
  x : R
  y : R

/-- A 2D displacement vector with horizontal component `dx` and vertical component `dy`. -/
structure Vec2D (R : Type) where
  dx : R
  dy : R

section Geometry

variable {R : Type} [CommRing R]

/-- The displacement vector pointing from `P` to `Q`. -/
def vec (P Q : Point2D R) : Vec2D R :=
  ⟨Q.x - P.x, Q.y - P.y⟩

/-- Componentwise addition of two 2D vectors. -/
def Vec2D.add (u v : Vec2D R) : Vec2D R :=
  ⟨u.dx + v.dx, u.dy + v.dy⟩

/-- Reversing the direction of a 2D vector. -/
def Vec2D.neg (u : Vec2D R) : Vec2D R :=
  ⟨-u.dx, -u.dy⟩

/-- The Euclidean dot product (inner product) of two 2D vectors. -/
def dot (u v : Vec2D R) : R :=
  u.dx * v.dx + u.dy * v.dy

/-- The squared Euclidean length of a vector: `‖u‖² = dx² + dy²`. -/
def normSq (u : Vec2D R) : R :=
  dot u u

/-- The squared Euclidean distance between two points `P` and `Q`. -/
def distSq (P Q : Point2D R) : R :=
  normSq (vec P Q)

/-- Two vectors are perpendicular (orthogonal) when their dot product is zero. -/
def Perp (u v : Vec2D R) : Prop :=
  dot u v = 0

/-- Triangle `A-B-C` has a right angle at vertex `B` when the two legs `BA` and `BC`
    meeting at `B` are perpendicular. -/
def RightAngleAt (A B C : Point2D R) : Prop :=
  Perp (vec B A) (vec B C)

/-!
## 3. Fundamental Vector Lemmas
-/

/-- Vector triangle law: going from `A` to `B` and then from `B` to `C` reaches `C` from `A`. -/
theorem vec_add_decomp (A B C : Point2D R) :
    (vec A B).add (vec B C) = vec A C := by
  simp only [vec, Vec2D.add]
  rw [sub_add_sub_cancel A.x B.x C.x, sub_add_sub_cancel A.y B.y C.y]

/-- Reversing the endpoints of a segment negates its displacement vector. -/
theorem vec_rev (P Q : Point2D R) : vec P Q = (vec Q P).neg := by
  simp only [vec, Vec2D.neg]
  rw [neg_sub, neg_sub]

/-- Squared distance is symmetric: `distSq P Q = distSq Q P`. -/
theorem distSq_symm (P Q : Point2D R) : distSq P Q = distSq Q P := by
  calc distSq P Q
      = normSq (vec P Q)               := rfl
    _ = normSq (vec Q P).neg           := by rw [vec_rev P Q]
    _ = (-(vec Q P).dx) * (-(vec Q P).dx) + (-(vec Q P).dy) * (-(vec Q P).dy) := rfl
    _ = (vec Q P).dx * (vec Q P).dx + (vec Q P).dy * (vec Q P).dy := by
          rw [neg_mul_neg, neg_mul_neg]
    _ = distSq Q P                     := rfl

/-- Symmetry of the dot product: `u · v = v · u`. -/
theorem dot_comm (u v : Vec2D R) : dot u v = dot v u := by
  simp only [dot]
  rw [CommRing.mul_comm u.dx v.dx, CommRing.mul_comm u.dy v.dy]

/-- Left additivity of the dot product: `(u + v) · w = u · w + v · w`. -/
theorem dot_add_left (u v w : Vec2D R) :
    dot (u.add v) w = dot u w + dot v w := by
  calc dot (u.add v) w
      = (u.dx + v.dx) * w.dx + (u.dy + v.dy) * w.dy                := rfl
    _ = (u.dx * w.dx + v.dx * w.dx) + (u.dy * w.dy + v.dy * w.dy)  := by
          rw [right_distrib, right_distrib]
    _ = (u.dx * w.dx + u.dy * w.dy) + (v.dx * w.dx + v.dy * w.dy)  :=
          add_add_add_comm (u.dx * w.dx) (v.dx * w.dx) (u.dy * w.dy) (v.dy * w.dy)
    _ = dot u w + dot v w                                          := rfl

/-- Right additivity of the dot product: `u · (v + w) = u · v + u · w`. -/
theorem dot_add_right (u v w : Vec2D R) :
    dot u (v.add w) = dot u v + dot u w := by
  calc dot u (v.add w)
      = dot (v.add w) u         := dot_comm u (v.add w)
    _ = dot v u + dot w u       := dot_add_left v w u
    _ = dot u v + dot u w       := by rw [dot_comm v u, dot_comm w u]

/-- Negating the first vector negates the dot product: `(-u) · v = -(u · v)`. -/
theorem dot_neg_left (u v : Vec2D R) : dot u.neg v = -(dot u v) := by
  calc dot u.neg v
      = (-u.dx) * v.dx + (-u.dy) * v.dy   := rfl
    _ = -(u.dx * v.dx) + -(u.dy * v.dy)   := by rw [neg_mul, neg_mul]
    _ = -(u.dx * v.dx + u.dy * v.dy)      := (neg_add (u.dx * v.dx) (u.dy * v.dy)).symm
    _ = -(dot u v)                         := rfl

/-- Perpendicularity is preserved when reversing the first vector. -/
theorem perp_neg_left {u v : Vec2D R} (h : Perp u v) : Perp u.neg v := by
  change dot u v = 0 at h
  change dot u.neg v = 0
  calc dot u.neg v
      = -(dot u v) := dot_neg_left u v
    _ = -0         := by rw [h]
    _ = 0          := neg_zero

/-- Vector Law of Cosines: `‖u + v‖² = ‖u‖² + ‖v‖² + 2(u · v)`. -/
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

/-!
## 4. The Pythagorean Theorem (Vector Form and Coordinate-Plane Form)
-/

/-- **Pythagorean Theorem (Vector Form):**
    If two 2D vectors `u` and `v` are perpendicular (`dot u v = 0`),
    then `‖u + v‖² = ‖u‖² + ‖v‖²`. -/
theorem pythagorean_vectors (u v : Vec2D R) (h : Perp u v) :
    normSq (u.add v) = normSq u + normSq v := by
  change dot u v = 0 at h
  calc normSq (u.add v)
      = normSq u + normSq v + (dot u v + dot u v) := normSq_add u v
    _ = normSq u + normSq v + (0 + 0)             := by rw [h]
    _ = normSq u + normSq v + 0                   := by rw [CommRing.add_zero]
    _ = normSq u + normSq v                       := CommRing.add_zero (normSq u + normSq v)

/-- **Pythagorean Theorem (Euclidean Plane Form):**
    For any three points `A`, `B`, `C` in the 2D plane, if triangle `A-B-C` has a
    right angle at `B`, then the square of the hypotenuse `AC` equals the sum of
    the squares of the two legs `AB` and `BC`:
      `distSq A C = distSq A B + distSq B C`. -/
theorem pythagorean_theorem (A B C : Point2D R) (h : RightAngleAt A B C) :
    distSq A C = distSq A B + distSq B C := by
  -- Step 1: Convert `vec B A ⊥ vec B C` into `vec A B ⊥ vec B C` by reversing `vec B A`.
  have hperp : Perp (vec A B) (vec B C) := by
    rw [vec_rev A B]
    exact perp_neg_left h
  -- Step 2: Decompose the hypotenuse `vec A C` as `vec A B + vec B C` and apply the vector theorem.
  calc distSq A C
      = normSq (vec A C)                      := rfl
    _ = normSq ((vec A B).add (vec B C))      := by rw [← vec_add_decomp A B C]
    _ = normSq (vec A B) + normSq (vec B C)   := pythagorean_vectors (vec A B) (vec B C) hperp
    _ = distSq A B + distSq B C               := rfl

/-!
## 5. The Converse and Full If-and-Only-If Characterization
-/

/-- **Converse of the Pythagorean Theorem:**
    In any coordinate ring where `x + x = 0` implies `x = 0` (which holds for
    integers, rationals, and real numbers), if `distSq A C = distSq A B + distSq B C`,
    then triangle `A-B-C` must have a right angle at `B`. -/
theorem pythagorean_converse
    (no_two_torsion : ∀ x : R, x + x = 0 → x = 0)
    (A B C : Point2D R)
    (h : distSq A C = distSq A B + distSq B C) :
    RightAngleAt A B C := by
  -- Expand `distSq A C` via `vec A C = vec A B + vec B C` and the Vector Law of Cosines.
  have h_expand :
      distSq A B + distSq B C + (dot (vec A B) (vec B C) + dot (vec A B) (vec B C))
      = distSq A B + distSq B C + 0 := by
    calc distSq A B + distSq B C + (dot (vec A B) (vec B C) + dot (vec A B) (vec B C))
        = normSq ((vec A B).add (vec B C))  := (normSq_add (vec A B) (vec B C)).symm
      _ = normSq (vec A C)                  := by rw [vec_add_decomp A B C]
      _ = distSq A C                        := rfl
      _ = distSq A B + distSq B C           := h
      _ = distSq A B + distSq B C + 0       := (CommRing.add_zero _).symm
  -- Cancel `distSq A B + distSq B C` from both sides to isolate `2 * (AB · BC) = 0`.
  have h_double : dot (vec A B) (vec B C) + dot (vec A B) (vec B C) = 0 :=
    add_cancel_left h_expand
  -- Divide by 2 (using `no_two_torsion`) to get `AB · BC = 0`.
  have h_ab_bc : Perp (vec A B) (vec B C) :=
    no_two_torsion (dot (vec A B) (vec B C)) h_double
  -- Reverse `vec A B` to `vec B A` to conclude `BA ⊥ BC`, i.e., a right angle at `B`.
  unfold RightAngleAt
  rw [vec_rev B A]
  exact perp_neg_left h_ab_bc

/-- **Full Equivalence:**
    `distSq A C = distSq A B + distSq B C` holds if and only if triangle `A-B-C`
    has a right angle at `B`. -/
theorem pythagorean_iff
    (no_two_torsion : ∀ x : R, x + x = 0 → x = 0)
    (A B C : Point2D R) :
    distSq A C = distSq A B + distSq B C ↔ RightAngleAt A B C :=
  ⟨pythagorean_converse no_two_torsion A B C, pythagorean_theorem A B C⟩

/-!
## 6. Classical Area-Dissection Connection (Four Right Triangles in a Square)

Place four identical right triangles with legs `a`, `b` and hypotenuse `c` inside
a large square of side `a + b`, framing a tilted inner square of side `c`.
The total area `(a + b)²` equals the inner square `c²` plus four triangles of
combined area `4 * (a * b / 2) = a * b + a * b`. Equating both expressions for
the large square's area proves `c² = a² + b²`.
-/

theorem bhaskara_dissection (a b c : R)
    (h_area : (a + b) * (a + b) = c * c + (a * b + a * b)) :
    c * c = a * a + b * b := by
  have h_expand : (a + b) * (a + b) = (a * a + b * b) + (a * b + a * b) := by
    calc (a + b) * (a + b)
        = a * (a + b) + b * (a + b)                 := right_distrib a b (a + b)
      _ = (a * a + a * b) + (b * a + b * b)         := by rw [CommRing.left_distrib, CommRing.left_distrib]
      _ = (a * a + a * b) + (a * b + b * b)         := by rw [CommRing.mul_comm b a]
      _ = (a * a + a * b) + (b * b + a * b)         := by rw [CommRing.add_comm (a * b) (b * b)]
      _ = (a * a + b * b) + (a * b + a * b)         :=
            add_add_add_comm (a * a) (a * b) (b * b) (a * b)
  have h_eq : c * c + (a * b + a * b) = (a * a + b * b) + (a * b + a * b) := by
    rw [← h_area, h_expand]
  exact add_cancel_right h_eq

end Geometry

/-!
## 7. Concrete Instantiation on `Int` and Verified Examples
-/

instance : CommRing Int where
  toOfNat        := inferInstance
  one            := 1
  add_assoc      := Int.add_assoc
  add_comm       := Int.add_comm
  add_zero       := Int.add_zero
  add_neg_cancel := fun a => by change a + (-a) = (0 : Int); omega
  sub_eq_add_neg := fun a b => Int.sub_eq_add_neg
  mul_assoc      := Int.mul_assoc
  mul_comm       := Int.mul_comm
  mul_one        := Int.mul_one
  left_distrib   := Int.mul_add

theorem int_no_two_torsion (x : Int) (h : x + x = 0) : x = 0 := by
  omega

/-- Example 1: Classic axis-aligned 3-4-5 right triangle. -/
example :
    let A : Point2D Int := ⟨0, 0⟩
    let B : Point2D Int := ⟨3, 0⟩
    let C : Point2D Int := ⟨3, 4⟩
    distSq A C = distSq A B + distSq B C := by
  apply pythagorean_theorem
  rfl

/-- Example 2: A tilted (non-axis-aligned) right triangle with legs of length
    5 and 10, and hypotenuse of length `sqrt(125)`. Neither leg is horizontal
    or vertical, and the hypotenuse is irrational, yet the squared-distance
    identity holds with exact arithmetic. -/
example :
    let A : Point2D Int := ⟨1, 1⟩
    let B : Point2D Int := ⟨5, 4⟩
    let C : Point2D Int := ⟨-1, 12⟩
    distSq A C = distSq A B + distSq B C := by
  apply pythagorean_theorem
  rfl

/-- Example 3: Using the converse on the 5-12-13 triangle to prove the angle at `B` is 90 degrees. -/
example :
    let A : Point2D Int := ⟨0, 0⟩
    let B : Point2D Int := ⟨5, 0⟩
    let C : Point2D Int := ⟨5, 12⟩
    RightAngleAt A B C := by
  apply pythagorean_converse int_no_two_torsion
  rfl

end Pythagorean

/-!
## 8. Axiom Audit

Verify that none of the theorems rely on `sorryAx` or any custom axioms.
-/

#print axioms Pythagorean.pythagorean_vectors
#print axioms Pythagorean.pythagorean_theorem
#print axioms Pythagorean.pythagorean_converse
#print axioms Pythagorean.pythagorean_iff
#print axioms Pythagorean.bhaskara_dissection
