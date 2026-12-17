import Metric

/-! # Strict octahedral packing: the exact bound is thirteen -/

namespace ManhattanMST
open Finset
open scoped BigOperators
noncomputable section

lemma abs_sub_gap {a b : ℝ} :
    |a-b| = a+b-2*min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (by linarith)]
    ring

lemma one_coord_cap {x y : Vec} (hx : norm x = 1) (hy : norm y = 1)
    {i : Coord} (h : |x i-y i| + 1 ≤ |x i|+|y i|) : dist x y ≤ 1 := by
  let f := fun j : Coord => |x j|+|y j|-|x j-y j|
  have hg : ∀ j, 0 ≤ f j := by
    intro j
    unfold f
    have h' := abs_add_le (x j) (-y j)
    rw [abs_neg] at h'
    change |x j-y j| ≤ |x j|+|y j| at h'
    linarith
  have hi : 1 ≤ ∑ j : Coord, f j :=
    le_trans (by dsimp [f]; linarith) (Finset.single_le_sum (fun j _ => hg j) (mem_univ i))
  dsimp [f] at hi
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hi
  change 1 ≤ norm x + norm y - dist x y at hi
  linarith

def positiveSide (s : Bool) (a : ℝ) : Prop :=
  if s then 0 ≤ a else a ≤ 0

def cap (i : Coord) (s : Bool) (x : Vec) : Prop :=
  (1/2:ℝ) ≤ |x i| ∧ positiveSide s (x i)

/-- The bits specify the signs of coordinates 0, 1, 2. -/
def faceBits : Vertex → Bool × Bool × Bool :=
  ![(false,false,false),(true,false,false),(false,true,false),(true,true,false),
    (false,false,true),(true,false,true),(false,true,true),(true,true,true)]

def faceSign (v : Vertex) (j : Coord) : Bool :=
  ![(faceBits v).1,(faceBits v).2.1,(faceBits v).2.2] j

def center (v : Vertex) (x : Vec) : Prop :=
  ∀ j, |x j| ≤ 1/2 ∧ positiveSide (faceSign v j) (x j)

lemma sameSide_abs {a b : ℝ} {s : Bool}
    (ha : positiveSide s a) (hb : positiveSide s b) :
    |a-b| = |(|a|)-(|b|)| := by
  cases s
  · change a ≤ 0 at ha
    change b ≤ 0 at hb
    rw [abs_of_nonpos ha, abs_of_nonpos hb]
    have h : -a - -b = -(a-b) := by ring
    rw [h,abs_neg]
  · change 0 ≤ a at ha
    change 0 ≤ b at hb
    rw [abs_of_nonneg ha, abs_of_nonneg hb]

lemma diffSide_abs {a b : ℝ} {s t : Bool} (hd : s ≠ t)
    (ha : positiveSide s a) (hb : positiveSide t b) :
    |a-b| = |a|+|b| := by
  cases s <;> cases t
  · exact (hd rfl).elim
  · have ha' : a ≤ 0 := ha
    have hb' : 0 ≤ b := hb
    rw [abs_of_nonpos (show a-b ≤ 0 by linarith), abs_of_nonpos ha', abs_of_nonneg hb']
    ring
  · have ha' : 0 ≤ a := ha
    have hb' : b ≤ 0 := hb
    rw [abs_of_nonneg (show 0 ≤ a-b by linarith), abs_of_nonneg ha', abs_of_nonpos hb']
    ring
  · exact (hd rfl).elim

lemma cap_diameter {x y : Vec} {i : Coord} {s : Bool}
    (hx : norm x = 1) (hy : norm y = 1) (hxc : cap i s x) (hyc : cap i s y) :
    dist x y ≤ 1 := by
  apply one_coord_cap hx hy (i:=i)
  rw [sameSide_abs hxc.2 hyc.2, abs_sub_gap]
  linarith [le_min hxc.1 hyc.1]

lemma center_diameter {x y : Vec} {v : Vertex}
    (hx : norm x = 1) (hy : norm y = 1) (hxc : center v x) (hyc : center v y) :
    dist x y ≤ 1 := by
  have hi : ∑ j : Coord, max (|x j|) (|y j|) ≤ 3/2 := by
    calc
      _ ≤ ∑ _j : Coord, (1/2:ℝ) :=
        Finset.sum_le_sum (fun j _ => max_le (hxc j).1 (hyc j).1)
      _ = _ := by norm_num
  have hsum : (∑ j : Coord, |x j-y j|) =
      2*(∑ j : Coord, max (|x j|) (|y j|)) - norm x - norm y := by
    unfold norm
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [sameSide_abs (hxc j).2 (hyc j).2, abs_sub_gap]
    rcases le_total (|x j|) (|y j|) with h | h
    · rw [min_eq_left h,max_eq_right h]
      ring
    · rw [min_eq_right h,max_eq_left h]
      ring
  change dist x y = _ at hsum
  linarith

lemma faceBits_surj : Function.Surjective faceBits := by
  intro u
  obtain ⟨a,b,c⟩ := u
  cases a <;> cases b <;> cases c
  all_goals first
    | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩
    | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩ | exact ⟨7,rfl⟩

abbrev Region := Sum (Coord × Bool) Vertex

def inRegion (r : Region) (x : Vec) : Prop :=
  match r with
  | .inl (i,s) => cap i s x
  | .inr v => center v x

lemma region_diameter {x y : Vec} {r : Region} (hx : norm x = 1) (hy : norm y = 1)
    (hxr : inRegion r x) (hyr : inRegion r y) : dist x y ≤ 1 := by
  rcases r with ⟨i,s⟩ | v
  · exact cap_diameter hx hy hxr hyr
  · exact center_diameter hx hy hxr hyr

lemma cover (x : Vec) : ∃ r : Region, inRegion r x := by
  classical
  by_cases h : ∃ i : Coord, (1/2:ℝ) ≤ |x i|
  · obtain ⟨i,hi⟩ := h
    by_cases hpos : 0 ≤ x i
    · exact ⟨.inl (i,true),hi,hpos⟩
    · exact ⟨.inl (i,false),hi,le_of_lt (lt_of_not_ge hpos)⟩
  · let test : Coord → Bool := fun i => decide (0 ≤ x i)
    obtain ⟨v,hv⟩ := faceBits_surj (test 0,test 1,test 2)
    refine ⟨.inr v,?_⟩
    intro i
    have hi : |x i| ≤ 1/2 := by
      by_contra! hf
      exact h ⟨i,hf.le⟩
    have hh : faceSign v i = test i := by
      unfold faceSign
      rw [hv]
      fin_cases i <;> rfl
    refine ⟨hi,?_⟩
    rw [hh]
    by_cases hp : 0 ≤ x i
    · simp [positiveSide,test,hp]
    · have hp' : x i ≤ 0 := le_of_lt (lt_of_not_ge hp)
      simpa [positiveSide,test,hp] using hp'

/-- Fourteen separated unit vectors would occupy all fourteen regions. -/
lemma obtain_centers (X : Fin 14 → Vec) (hu : ∀ i, norm (X i) = 1)
    (hs : ∀ i j, i ≠ j → 1 < dist (X i) (X j)) :
    ∃ Y : Vertex → Vec, (∀ v, norm (Y v) = 1) ∧ (∀ v, center v (Y v)) ∧
      (∀ u v, u ≠ v → 1 < dist (Y u) (Y v)) := by
  classical
  choose r hr using fun i => cover (X i)
  have th : Function.Injective r := by
    intro i j h
    by_contra hn
    have h' : inRegion (r i) (X j) := by rw [h]; exact hr j
    have := region_diameter (hu i) (hu j) (hr i) h'
    linarith [hs i j hn]
  have hc : Fintype.card (Fin 14) = Fintype.card Region := by decide
  have hsurj := (Fintype.bijective_iff_injective_and_card _).mpr ⟨th,hc⟩
  choose f hf using fun v : Vertex => hsurj.surjective (Sum.inr v)
  refine ⟨fun v => X (f v),fun _ => hu _,?_,?_⟩
  · intro v
    have hh := hr (f v)
    rw [hf v] at hh
    exact hh
  · intro u v huv
    apply hs
    intro he
    apply huv
    have H := congrArg r he
    rw [hf u,hf v] at H
    exact Sum.inr.inj H

/-! ## A finite certificate on the sign cube -/

def edgeLeft : EId → Vertex := ![0,0,0,1,1,2,2,3,4,4,5,6]
def edgeRight : EId → Vertex := ![1,2,4,3,5,3,6,7,5,6,7,7]
def direction : EId → Coord := ![0,1,2,1,2,0,2,2,0,1,1,0]
def firstOther : Coord → Coord := ![1,0,0]
def secondOther : Coord → Coord := ![2,2,1]

/-- Every simple cycle of the sign cube, by edge identifiers. -/
def cubeCycles : List (List EId) :=
  [[0,3,5,1],
   [0,3,5,6,11,10,8,2],
   [0,3,5,6,9,2],
   [0,3,7,11,9,2],
   [0,3,7,11,6,1],
   [0,3,7,10,8,9,6,1],
   [0,3,7,10,8,2],
   [0,4,8,9,11,7,5,1],
   [0,4,8,9,6,1],
   [0,4,8,2],
   [0,4,10,11,9,2],
   [0,4,10,11,6,1],
   [0,4,10,7,5,1],
   [0,4,10,7,5,6,9,2],
   [1,5,3,4,8,2],
   [1,5,3,4,10,11,9,2],
   [1,5,7,11,9,2],
   [1,5,7,10,8,2],
   [1,6,11,10,8,2],
   [1,6,11,7,3,4,8,2],
   [1,6,9,2],
   [3,5,6,11,10,4],
   [3,5,6,9,8,4],
   [3,7,11,9,8,4],
   [3,7,10,4],
   [5,7,11,6],
   [5,7,10,8,9,6],
   [8,10,11,9]]

def other1 (e : EId) := firstOther (direction e)
def other2 (e : EId) := secondOther (direction e)

lemma cube_sign_flips : ∀ e : EId, faceSign (edgeLeft e) (direction e) ≠
    faceSign (edgeRight e) (direction e) := by decide

lemma cube_sign_keeps : ∀ (e : EId) (j : Coord), j ≠ direction e →
    faceSign (edgeLeft e) j = faceSign (edgeRight e) j := by decide

lemma edge_distinct : ∀ (e : EId), edgeLeft e ≠ edgeRight e := by decide

lemma other1_ne (e : EId) : other1 e ≠ direction e := by
  unfold other1
  generalize direction e = i
  fin_cases i <;> decide

lemma other2_ne (e : EId) : other2 e ≠ direction e := by
  unfold other2
  generalize direction e = i
  fin_cases i <;> decide

lemma sum_axes (f : Coord → ℝ) (i : Coord) :
    (∑ j, f j) = f i + f (firstOther i) + f (secondOther i) := by
  fin_cases i <;> simp [Fin.sum_univ_succ,firstOther,secondOther] <;> ring

def tagsLeft (o : EId → Bool) (e : EId) : Vertex × Coord :=
  (edgeLeft e, if o e then other1 e else other2 e)
def tagsRight (o : EId → Bool) (e : EId) : Vertex × Coord :=
  (edgeRight e, if o e then other2 e else other1 e)

def labels (es : List EId) (o : EId → Bool) : List (Vertex × Coord) :=
  es.flatMap fun e => [tagsLeft o e, tagsRight o e]

def vertexSupport (ls : List (Vertex × Coord)) : Finset Vertex :=
  (ls.map Prod.fst).toFinset

/-- A nonempty cycle with no repeated coordinate at any of its vertices. -/
def cert (es : List EId) (o : EId → Bool) : Bool :=
  decide (es ≠ [] ∧ (labels es o).Nodup ∧ (vertexSupport (labels es o)).card = es.length)

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

lemma words_cover {w : List Bool} : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    rw [List.length_cons, words, List.mem_append]
    cases a
    · exact Or.inl (List.mem_map.mpr ⟨w,ih,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨w,ih,rfl⟩)

def interpret (w : List Bool) (e : EId) : Bool := w[e.val]?.getD false

private def cubeSearch (n : ℕ) (p : List Bool) : Bool :=
  (words n).all (fun w => cubeCycles.any (fun es => cert es (interpret (p ++ w))))

private lemma mergeChunks {n : ℕ} {p : List Bool}
    (h₀ : cubeSearch n (p ++ [false]) = true)
    (h₁ : cubeSearch n (p ++ [true]) = true) : cubeSearch (n+1) p = true := by
  simpa only [cubeSearch, words, List.all_append, List.all_map, Function.comp_def,
    List.append_assoc, List.singleton_append, Bool.and_eq_true] using And.intro h₀ h₁

private def labelKey (a : Vertex × Coord) : Nat := 3*a.1.val+a.2.val

private def packedTags (e : EId) (b : Bool) : Nat × Nat :=
  match e.val with
  | 0 => if b then (1,5) else (2,4)
  | 1 => if b then (0,8) else (2,6)
  | 2 => if b then (0,13) else (1,12)
  | 3 => if b then (3,11) else (5,9)
  | 4 => if b then (3,16) else (4,15)
  | 5 => if b then (7,11) else (8,10)
  | 6 => if b then (6,19) else (7,18)
  | 7 => if b then (9,22) else (10,21)
  | 8 => if b then (13,17) else (14,16)
  | 9 => if b then (12,20) else (14,18)
  | 10 => if b then (15,23) else (17,21)
  | 11 => if b then (19,23) else (20,22)
  | _ => (0,0)

private lemma packedTags_ok : ∀ (e : EId) (b : Bool), packedTags e b =
    (labelKey (tagsLeft (fun _ => b) e), labelKey (tagsRight (fun _ => b) e)) := by decide

private def packedLabels (o : EId → Bool) : List EId → List Nat
  | [] => []
  | e :: tail => let k := packedTags e (o e); k.1 :: k.2 :: packedLabels o tail

private lemma packedLabels_ok (o : EId → Bool) (es : List EId) :
    packedLabels o es = (labels es o).map labelKey := by
  induction es with
  | nil => rfl
  | cons e tail ih =>
    simp only [packedLabels, labels, List.flatMap_cons,
      List.map_cons, List.cons_append, List.nil_append, packedTags_ok, ih]
    rfl

private def noRepeat : List Nat → Bool
  | [] => true
  | x :: tail => !tail.contains x && noRepeat tail

private lemma noRepeat_ok {xs : List Nat} (h : noRepeat xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x tail ih =>
    simp only [noRepeat,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩

private lemma support_fixed (o : EId → Bool) (es : List EId) :
    vertexSupport (labels es o) = vertexSupport (labels es (fun _ => false)) := by
  have hh : (labels es o).map Prod.fst = (labels es (fun _ => false)).map Prod.fst := by
    induction es with
    | nil => rfl
    | cons e tail ih =>
      change ([tagsLeft o e,tagsRight o e] ++ labels tail o).map Prod.fst =
        ([tagsLeft (fun _ => false) e,tagsRight (fun _ => false) e] ++
          labels tail (fun _ => false)).map Prod.fst
      simp only [List.map_append,List.map_cons,List.map_nil,ih,tagsLeft,tagsRight]
  exact congrArg List.toFinset hh

private def shapeOK (es : List EId) : Bool := decide (es ≠ [] ∧
  (vertexSupport (labels es (fun _ => false))).card = es.length)

private lemma all_shapes : cubeCycles.all shapeOK = true := by decide

private lemma fastCert_ok {es : List EId} {o : EId → Bool} (he : es ∈ cubeCycles)
    (h : noRepeat (packedLabels o es) = true) : cert es o = true := by
  have hs : es ≠ [] ∧ (vertexSupport (labels es (fun _ => false))).card = es.length :=
    of_decide_eq_true (List.all_eq_true.mp all_shapes es he)
  have hn := noRepeat_ok h
  rw [packedLabels_ok] at hn
  apply decide_eq_true
  refine ⟨hs.1,List.Nodup.of_map labelKey hn,?_⟩
  rw [support_fixed]
  exact hs.2

private def verifyWitnesses (p : List Bool) : List (List Bool) → List Nat → Bool
  | [], [] => true
  | w :: ws, i :: is =>
      (match cubeCycles[i]? with
       | some es => noRepeat (packedLabels (interpret (p ++ w)) es)
       | none => false) && verifyWitnesses p ws is
  | _, _ => false

private theorem verifyWitnesses_sound (p : List Bool) (ws : List (List Bool)) (ids : List Nat)
    (h : verifyWitnesses p ws ids = true) :
    ws.all (fun w => cubeCycles.any (fun es => cert es (interpret (p ++ w)))) = true := by
  induction ws generalizing ids with
  | nil => rfl
  | cons w tail ih =>
    cases ids with
    | nil => simp [verifyWitnesses] at h
    | cons i is =>
      simp only [verifyWitnesses,Bool.and_eq_true] at h
      simp only [List.all_cons,Bool.and_eq_true]
      refine ⟨?_,ih is h.2⟩
      have hh := h.1
      cases hi : cubeCycles[i]? with
      | none => simp [hi] at hh
      | some es =>
        rw [hi] at hh
        exact List.any_eq_true.mpr ⟨es,List.mem_of_getElem? hi,fastCert_ok (List.mem_of_getElem? hi) hh⟩

private lemma verifyChunk {n : ℕ} {p : List Bool} {ids : List Nat}
    (h : verifyWitnesses p (words n) ids = true) : cubeSearch n p = true :=
  verifyWitnesses_sound p (words n) ids h

/- 4096 witnesses generated by a short independent script; Lean validates
   each chosen cycle in 32 disjoint 128-word slices by kernel reduction. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk0 : cubeSearch 7 [false,false,false,false,false] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,14,27,6,6,3,3,27,3,14,14,6,6,14,25,14,25,14,25,14,25,14,25,27,25,14,25,14,25,
    2,2,2,2,14,27,6,6,2,2,27,2,14,14,6,6,2,2,2,2,14,27,14,14,2,2,27,2,14,14,14,14,
    3,3,3,3,14,27,6,6,3,3,27,3,14,14,6,6,14,14,14,14,14,27,14,14,14,14,27,14,14,14,14,14,
    25,2,25,2,25,27,25,6,25,2,25,2,25,14,25,6,2,2,2,2,14,27,14,14,2,2,27,2,14,14,14,14])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk1 : cubeSearch 7 [false,false,false,false,true] = true := by
  apply verifyChunk (ids:=[
    3,3,24,24,18,27,24,24,9,9,9,9,9,9,9,9,10,25,10,25,17,25,17,25,9,9,9,9,9,9,9,9,
    2,2,24,24,21,27,24,24,9,9,9,9,9,9,9,9,2,2,2,2,17,27,17,17,9,9,9,9,9,9,9,9,
    3,3,24,24,18,27,24,24,9,9,9,9,9,9,9,9,10,10,10,16,17,27,17,17,9,9,9,9,9,9,9,9,
    25,2,24,24,25,27,24,24,9,9,9,9,9,9,9,9,2,2,2,2,17,27,17,17,9,9,9,9,9,9,9,9])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk2 : cubeSearch 7 [false,false,false,true,false] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,14,27,6,6,3,3,27,3,14,14,6,6,24,24,6,25,24,24,6,25,24,24,27,25,24,24,6,25,
    2,2,2,2,14,27,6,6,2,2,27,2,14,14,6,6,24,24,2,2,24,24,6,6,24,24,27,2,24,24,6,6,
    3,3,3,3,18,27,6,6,3,3,27,3,19,23,6,6,24,24,6,3,24,24,6,6,24,24,27,3,24,24,6,6,
    25,3,25,3,25,27,25,6,25,3,25,3,25,23,25,6,24,24,6,3,24,24,6,6,24,24,27,3,24,24,6,6])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk3 : cubeSearch 7 [false,false,false,true,true] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,18,27,6,6,9,9,9,9,9,9,9,9,6,25,6,25,6,25,6,25,9,9,9,9,9,9,9,9,
    2,2,2,2,1,27,6,6,9,9,9,9,9,9,9,9,2,2,2,2,6,27,6,6,9,9,9,9,9,9,9,9,
    3,3,3,3,18,27,6,6,9,9,9,9,9,9,9,9,6,3,6,3,6,27,6,6,9,9,9,9,9,9,9,9,
    25,3,25,3,25,27,25,6,9,9,9,9,9,9,9,9,6,3,6,3,6,27,6,6,9,9,9,9,9,9,9,9])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk4 : cubeSearch 7 [false,false,true,false,false] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,20,20,20,20,3,3,27,3,20,20,20,20,14,25,14,25,20,20,20,20,21,25,27,25,20,20,20,20,
    2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,
    3,3,3,3,20,20,20,20,3,3,27,3,20,20,20,20,14,14,14,14,20,20,20,20,15,16,27,16,20,20,20,20,
    25,2,25,2,25,27,25,2,25,2,25,2,25,2,25,2,2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk5 : cubeSearch 7 [false,false,true,false,true] = true := by
  apply verifyChunk (ids:=[
    3,3,24,24,20,20,20,20,3,3,24,24,20,20,20,20,10,25,10,25,20,20,20,20,10,25,27,25,20,20,20,20,
    2,2,24,24,2,27,24,24,2,2,24,24,2,2,24,24,2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,
    3,3,24,24,20,20,20,20,3,3,24,24,20,20,20,20,10,10,10,16,20,20,20,20,10,10,27,16,20,20,20,20,
    25,2,24,24,25,27,24,24,25,2,24,24,25,2,24,24,2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk6 : cubeSearch 7 [false,false,true,true,false] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,20,20,20,20,3,3,27,3,20,20,20,20,24,24,6,25,20,20,20,20,24,24,27,25,20,20,20,20,
    2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,24,24,2,2,24,24,2,2,24,24,27,2,24,24,2,2,
    3,3,3,3,20,20,20,20,3,3,27,3,20,20,20,20,24,24,6,3,20,20,20,20,24,24,27,3,20,20,20,20,
    25,3,25,3,25,27,25,3,25,3,25,3,25,3,25,3,24,24,6,3,24,24,6,3,24,24,27,3,24,24,26,3])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk7 : cubeSearch 7 [false,false,true,true,true] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,20,20,20,20,3,3,27,3,20,20,20,20,6,25,6,25,20,20,20,20,10,25,27,25,20,20,20,20,
    2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,
    3,3,3,3,20,20,20,20,3,3,27,3,20,20,20,20,6,3,6,3,20,20,20,20,10,3,27,3,20,20,20,20,
    25,3,25,3,25,27,25,3,25,3,25,3,25,3,25,3,6,3,6,3,6,27,6,3,10,3,27,3,13,3,26,3])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk8 : cubeSearch 7 [false,true,false,false,false] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,4,27,4,4,3,3,27,3,4,4,4,4,18,25,18,25,18,25,18,25,21,25,27,25,21,25,18,25,
    20,20,20,20,4,27,4,6,20,20,20,20,4,22,4,6,20,20,20,20,18,27,18,22,20,20,20,20,21,22,18,22,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk9 : cubeSearch 7 [false,true,false,false,true] = true := by
  apply verifyChunk (ids:=[
    3,3,24,24,4,27,24,24,9,9,9,9,9,9,9,9,10,25,10,25,11,25,11,25,9,9,9,9,9,9,9,9,
    20,20,20,20,4,27,24,24,9,9,9,9,9,9,9,9,20,20,20,20,11,27,11,26,9,9,9,9,9,9,9,9,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk10 : cubeSearch 7 [false,true,false,true,false] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,4,27,4,4,3,3,27,3,4,4,4,4,24,24,6,25,24,24,6,25,24,24,27,25,24,24,6,25,
    20,20,20,20,4,27,4,6,20,20,20,20,4,22,4,6,20,20,20,20,24,24,6,6,20,20,20,20,24,24,6,6,
    3,3,3,3,4,27,4,4,3,3,27,3,4,4,4,4,24,24,6,3,24,24,6,4,24,24,27,3,24,24,6,4,
    20,20,20,20,25,27,25,6,20,20,20,20,25,23,25,6,20,20,20,20,24,24,6,6,20,20,20,20,24,24,6,6])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk11 : cubeSearch 7 [false,true,false,true,true] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,4,27,4,4,9,9,9,9,9,9,9,9,6,25,6,25,6,25,6,25,9,9,9,9,9,9,9,9,
    20,20,20,20,4,27,4,6,9,9,9,9,9,9,9,9,20,20,20,20,6,27,6,6,9,9,9,9,9,9,9,9,
    3,3,3,3,4,27,4,4,9,9,9,9,9,9,9,9,6,3,6,3,6,27,6,4,9,9,9,9,9,9,9,9,
    20,20,20,20,25,27,25,6,9,9,9,9,9,9,9,9,20,20,20,20,6,27,6,6,9,9,9,9,9,9,9,9])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk12 : cubeSearch 7 [false,true,true,false,false] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,2,27,2,2,3,3,27,3,2,2,2,2,21,25,1,25,2,25,2,25,21,25,27,25,2,25,2,25,
    2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk13 : cubeSearch 7 [false,true,true,false,true] = true := by
  apply verifyChunk (ids:=[
    3,3,24,24,2,27,24,24,3,3,24,24,2,2,24,24,10,25,10,25,2,25,2,25,10,25,27,25,2,25,2,25,
    2,2,24,24,2,27,24,24,2,2,24,24,2,2,24,24,2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk14 : cubeSearch 7 [false,true,true,true,false] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,2,27,2,2,3,3,27,3,2,2,2,2,24,24,6,25,24,24,2,25,24,24,27,25,24,24,2,25,
    2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,24,24,2,2,24,24,2,2,24,24,27,2,24,24,2,2,
    3,3,3,3,4,27,4,3,3,3,27,3,4,3,4,3,24,24,6,3,24,24,6,3,24,24,27,3,24,24,5,3,
    25,3,25,3,25,27,25,3,25,3,25,3,25,3,25,3,24,24,6,3,24,24,6,3,24,24,27,3,24,24,26,3])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk15 : cubeSearch 7 [false,true,true,true,true] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,2,27,2,2,3,3,27,3,2,2,2,2,6,25,6,25,2,25,2,25,10,25,27,25,2,25,2,25,
    2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,
    3,3,3,3,4,27,4,3,3,3,27,3,4,3,4,3,6,3,6,3,6,27,6,3,10,3,27,3,8,3,8,3,
    25,3,25,3,25,27,25,3,25,3,25,3,25,3,25,3,6,3,6,3,6,27,6,3,8,3,27,3,8,3,8,3])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk16 : cubeSearch 7 [true,false,false,false,false] = true := by
  apply verifyChunk (ids:=[
    11,11,14,14,8,27,8,8,11,11,27,14,8,8,8,8,11,25,14,25,8,25,8,25,11,25,27,25,8,25,8,25,
    14,14,14,14,14,27,14,14,14,14,27,14,14,14,14,14,12,12,14,14,12,27,14,14,12,12,27,14,12,12,14,14,
    11,11,14,14,8,27,8,8,11,11,27,14,8,8,8,8,11,11,14,14,8,27,8,8,11,11,27,14,8,8,8,8,
    25,14,25,14,25,27,25,14,25,14,25,14,25,14,25,14,12,12,14,14,12,27,14,14,12,12,27,14,12,12,14,14])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk17 : cubeSearch 7 [true,false,false,false,true] = true := by
  apply verifyChunk (ids:=[
    11,11,24,24,11,27,24,24,11,11,24,24,8,8,24,24,11,25,11,25,11,25,11,25,11,25,27,25,8,25,8,25,
    21,15,24,24,21,27,24,24,14,14,24,24,14,14,24,24,12,12,12,12,12,27,12,12,12,12,27,12,12,12,12,12,
    11,11,24,24,11,27,24,24,11,11,24,24,8,8,24,24,11,11,11,12,11,27,11,12,11,11,27,12,8,8,8,8,
    25,16,24,24,25,27,24,24,25,14,24,24,25,14,24,24,12,12,12,12,12,27,12,12,12,12,27,12,12,12,12,12])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk18 : cubeSearch 7 [true,false,false,true,false] = true := by
  apply verifyChunk (ids:=[
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    4,4,4,4,4,27,4,4,4,4,27,4,4,4,4,4,24,24,17,4,24,24,8,4,24,24,27,4,24,24,8,4,
    25,16,25,16,25,27,25,17,25,16,25,16,25,23,25,17,24,24,17,16,24,24,17,17,24,24,27,16,24,24,17,17])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk19 : cubeSearch 7 [true,false,false,true,true] = true := by
  apply verifyChunk (ids:=[
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    4,4,4,4,4,27,4,4,4,4,27,4,4,4,4,4,11,4,11,4,11,27,11,4,11,4,27,4,8,4,8,4,
    25,16,25,12,25,27,25,12,25,16,25,12,25,7,25,12,12,12,12,12,12,27,12,12,12,12,27,12,12,12,12,12])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk20 : cubeSearch 7 [true,false,true,false,false] = true := by
  apply verifyChunk (ids:=[
    9,9,9,9,9,9,9,9,10,10,27,23,20,20,20,20,9,9,9,9,9,9,9,9,10,25,27,25,20,20,20,20,
    9,9,9,9,9,9,9,9,10,10,27,22,21,10,22,22,9,9,9,9,9,9,9,9,10,10,27,16,12,10,22,16,
    9,9,9,9,9,9,9,9,10,10,27,16,20,20,20,20,9,9,9,9,9,9,9,9,10,10,27,16,20,20,20,20,
    9,9,9,9,9,9,9,9,25,10,25,16,25,10,25,16,9,9,9,9,9,9,9,9,10,10,27,16,12,10,22,16])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk21 : cubeSearch 7 [true,false,true,false,true] = true := by
  apply verifyChunk (ids:=[
    10,10,24,24,20,20,20,20,10,10,24,24,20,20,20,20,10,25,10,25,20,20,20,20,10,25,27,25,20,20,20,20,
    10,10,24,24,21,27,24,24,10,10,24,24,21,10,24,24,10,10,10,12,12,27,12,12,10,10,27,12,12,10,12,12,
    10,10,24,24,20,20,20,20,10,10,24,24,20,20,20,20,10,10,10,12,20,20,20,20,10,10,27,12,20,20,20,20,
    25,10,24,24,25,27,24,24,25,10,24,24,25,10,24,24,10,10,10,12,12,27,12,12,10,10,27,12,12,10,12,12])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk22 : cubeSearch 7 [true,false,true,true,false] = true := by
  apply verifyChunk (ids:=[
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    9,9,9,9,9,9,9,9,3,3,27,3,20,20,20,20,9,9,9,9,9,9,9,9,24,24,27,3,20,20,20,20,
    9,9,9,9,9,9,9,9,25,3,25,3,25,3,25,3,9,9,9,9,9,9,9,9,24,24,27,3,24,24,26,3])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk23 : cubeSearch 7 [true,false,true,true,true] = true := by
  apply verifyChunk (ids:=[
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    3,3,3,3,20,20,20,20,3,3,27,3,20,20,20,20,6,3,6,3,20,20,20,20,10,3,27,3,20,20,20,20,
    25,3,25,3,25,27,25,3,25,3,25,3,25,3,25,3,6,3,6,3,6,27,6,3,10,3,27,3,12,3,12,3])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk24 : cubeSearch 7 [true,true,false,false,false] = true := by
  apply verifyChunk (ids:=[
    11,11,18,19,8,27,8,8,11,11,27,23,8,8,8,8,11,25,18,25,8,25,8,25,11,25,27,25,8,25,8,25,
    20,20,20,20,8,27,8,8,20,20,20,20,8,8,8,8,20,20,20,20,8,27,8,8,20,20,20,20,8,8,8,8,
    11,11,14,14,8,27,8,8,11,11,27,14,8,8,8,8,11,11,14,14,8,27,8,8,11,11,27,14,8,8,8,8,
    20,20,20,20,25,27,25,8,20,20,20,20,25,8,25,8,20,20,20,20,8,27,8,8,20,20,20,20,8,8,8,8])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk25 : cubeSearch 7 [true,true,false,false,true] = true := by
  apply verifyChunk (ids:=[
    11,11,24,24,11,27,24,24,11,11,24,24,8,8,24,24,11,25,11,25,11,25,11,25,11,25,27,25,8,25,8,25,
    20,20,20,20,11,27,24,24,20,20,20,20,8,8,24,24,20,20,20,20,11,27,11,26,20,20,20,20,8,8,8,8,
    11,11,24,24,11,27,24,24,11,11,24,24,8,8,24,24,11,11,11,12,11,27,11,12,11,11,27,12,8,8,8,8,
    20,20,20,20,25,27,24,24,20,20,20,20,25,8,24,24,20,20,20,20,11,27,11,12,20,20,20,20,8,8,8,8])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk26 : cubeSearch 7 [true,true,false,true,false] = true := by
  apply verifyChunk (ids:=[
    4,4,4,4,4,27,4,4,4,4,27,4,4,4,4,4,24,24,18,25,24,24,8,25,24,24,27,25,24,24,8,25,
    20,20,20,20,4,27,4,8,20,20,20,20,4,8,4,8,20,20,20,20,24,24,8,8,20,20,20,20,24,24,8,8,
    4,4,4,4,4,27,4,4,4,4,27,4,4,4,4,4,24,24,17,4,24,24,8,4,24,24,27,4,24,24,8,4,
    20,20,20,20,25,27,25,8,20,20,20,20,25,8,25,8,20,20,20,20,24,24,8,8,20,20,20,20,24,24,8,8])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk27 : cubeSearch 7 [true,true,false,true,true] = true := by
  apply verifyChunk (ids:=[
    4,4,4,4,4,27,4,4,4,4,27,4,4,4,4,4,11,25,11,25,11,25,11,25,11,25,27,25,8,25,8,25,
    20,20,20,20,4,27,4,5,20,20,20,20,4,8,4,8,20,20,20,20,11,27,11,26,20,20,20,20,8,8,8,8,
    4,4,4,4,4,27,4,4,4,4,27,4,4,4,4,4,11,4,11,4,11,27,11,4,11,4,27,4,8,4,8,4,
    20,20,20,20,25,27,25,12,20,20,20,20,25,8,25,8,20,20,20,20,11,27,11,12,20,20,20,20,8,8,8,8])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk28 : cubeSearch 7 [true,true,true,false,false] = true := by
  apply verifyChunk (ids:=[
    9,9,9,9,9,9,9,9,10,10,27,23,8,8,8,8,9,9,9,9,9,9,9,9,10,25,27,25,8,25,8,25,
    9,9,9,9,9,9,9,9,8,8,27,8,8,8,8,8,9,9,9,9,9,9,9,9,8,8,27,8,8,8,8,8,
    9,9,9,9,9,9,9,9,10,10,27,23,8,8,8,8,9,9,9,9,9,9,9,9,10,10,27,7,8,8,8,8,
    9,9,9,9,9,9,9,9,25,8,25,8,25,8,25,8,9,9,9,9,9,9,9,9,8,8,27,8,8,8,8,8])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk29 : cubeSearch 7 [true,true,true,false,true] = true := by
  apply verifyChunk (ids:=[
    10,10,24,24,11,27,24,24,10,10,24,24,8,8,24,24,10,25,10,25,11,25,11,25,10,25,27,25,8,25,8,25,
    10,10,24,24,11,27,24,24,8,8,24,24,8,8,24,24,10,10,10,13,11,27,11,26,8,8,27,8,8,8,8,8,
    10,10,24,24,11,27,24,24,10,10,24,24,8,8,24,24,10,10,10,12,11,27,11,12,10,10,27,12,8,8,8,8,
    25,10,24,24,25,27,24,24,25,8,24,24,25,8,24,24,10,10,10,12,11,27,11,12,8,8,27,8,8,8,8,8])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk30 : cubeSearch 7 [true,true,true,true,false] = true := by
  apply verifyChunk (ids:=[
    9,9,9,9,9,9,9,9,3,3,27,3,2,2,2,2,9,9,9,9,9,9,9,9,24,24,27,25,24,24,2,25,
    9,9,9,9,9,9,9,9,2,2,27,2,2,2,2,2,9,9,9,9,9,9,9,9,24,24,27,2,24,24,2,2,
    9,9,9,9,9,9,9,9,3,3,27,3,4,3,4,3,9,9,9,9,9,9,9,9,24,24,27,3,24,24,8,3,
    9,9,9,9,9,9,9,9,25,3,25,3,25,3,25,3,9,9,9,9,9,9,9,9,24,24,27,3,24,24,8,3])
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem checkChunk31 : cubeSearch 7 [true,true,true,true,true] = true := by
  apply verifyChunk (ids:=[
    3,3,3,3,2,27,2,2,3,3,27,3,2,2,2,2,6,25,6,25,2,25,2,25,10,25,27,25,2,25,2,25,
    2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,2,2,2,2,2,27,2,2,2,2,27,2,2,2,2,2,
    3,3,3,3,4,27,4,3,3,3,27,3,4,3,4,3,6,3,6,3,6,27,6,3,10,3,27,3,8,3,8,3,
    25,3,25,3,25,27,25,3,25,3,25,3,25,3,25,3,6,3,6,3,6,27,6,3,8,3,27,3,8,3,8,3])
  decide

theorem finite_cube_check : (words 12).all (fun w =>
    cubeCycles.any (fun es => cert es (interpret w))) = true := by
  change cubeSearch 12 [] = true
  exact (mergeChunks (n:=11) (p:=[]) (mergeChunks (n:=10) (p:=[false]) (mergeChunks (n:=9) (p:=[false,false]) (mergeChunks (n:=8) (p:=[false,false,false]) (mergeChunks (n:=7) (p:=[false,false,false,false]) checkChunk0 checkChunk1) (mergeChunks (n:=7) (p:=[false,false,false,true]) checkChunk2 checkChunk3)) (mergeChunks (n:=8) (p:=[false,false,true]) (mergeChunks (n:=7) (p:=[false,false,true,false]) checkChunk4 checkChunk5) (mergeChunks (n:=7) (p:=[false,false,true,true]) checkChunk6 checkChunk7))) (mergeChunks (n:=9) (p:=[false,true]) (mergeChunks (n:=8) (p:=[false,true,false]) (mergeChunks (n:=7) (p:=[false,true,false,false]) checkChunk8 checkChunk9) (mergeChunks (n:=7) (p:=[false,true,false,true]) checkChunk10 checkChunk11)) (mergeChunks (n:=8) (p:=[false,true,true]) (mergeChunks (n:=7) (p:=[false,true,true,false]) checkChunk12 checkChunk13) (mergeChunks (n:=7) (p:=[false,true,true,true]) checkChunk14 checkChunk15)))) (mergeChunks (n:=10) (p:=[true]) (mergeChunks (n:=9) (p:=[true,false]) (mergeChunks (n:=8) (p:=[true,false,false]) (mergeChunks (n:=7) (p:=[true,false,false,false]) checkChunk16 checkChunk17) (mergeChunks (n:=7) (p:=[true,false,false,true]) checkChunk18 checkChunk19)) (mergeChunks (n:=8) (p:=[true,false,true]) (mergeChunks (n:=7) (p:=[true,false,true,false]) checkChunk20 checkChunk21) (mergeChunks (n:=7) (p:=[true,false,true,true]) checkChunk22 checkChunk23))) (mergeChunks (n:=9) (p:=[true,true]) (mergeChunks (n:=8) (p:=[true,true,false]) (mergeChunks (n:=7) (p:=[true,true,false,false]) checkChunk24 checkChunk25) (mergeChunks (n:=7) (p:=[true,true,false,true]) checkChunk26 checkChunk27)) (mergeChunks (n:=8) (p:=[true,true,true]) (mergeChunks (n:=7) (p:=[true,true,true,false]) checkChunk28 checkChunk29) (mergeChunks (n:=7) (p:=[true,true,true,true]) checkChunk30 checkChunk31)))))

lemma find_certificate (o : EId → Bool) :
    ∃ es, es ∈ cubeCycles ∧
      es ≠ [] ∧ (labels es o).Nodup ∧ (vertexSupport (labels es o)).card = es.length := by
  let w := List.ofFn o
  have hw : w ∈ words 12 := by simpa [w] using (words_cover (w:=w))
  have hi : interpret w = o := by
    funext e
    simp only [interpret,w,List.getElem?_ofFn,dite_eq_left e.isLt,Option.getD_some]
  obtain ⟨es,he,ht⟩ := List.any_eq_true.mp ((List.all_eq_true.mp finite_cube_check) w hw)
  rw [hi] at ht
  exact ⟨es,he,of_decide_eq_true ht⟩

lemma list_sum_to_set {α : Type*} [DecidableEq α] (f : α → ℝ)
    {ls : List α} (h : ls.Nodup) :
    (ls.map f).sum = ls.toFinset.sum f := by
  induction ls with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp [h.1, ih h.2,Finset.sum_insert]

lemma label_sum (es : List EId) (o : EId → Bool) (f : Vertex × Coord → ℝ) :
    ((labels es o).map f).sum =
      (es.map (fun e => f (tagsLeft o e) + f (tagsRight o e))).sum := by
  induction es with
  | nil => simp [labels]
  | cons e es ih =>
    change (List.map f ([tagsLeft o e, tagsRight o e]++labels es o)).sum = _
    simp [ih,add_assoc]

lemma weights_lower (f : EId → ℝ) (es : List EId) (h : ∀ e, 1 < f e) :
    (es.length:ℝ) ≤ (es.map f).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith [h e]

lemma weights_strict (f : EId → ℝ) {es : List EId} (he : es ≠ []) (h : ∀ e, 1 < f e) :
    (es.length:ℝ) < (es.map f).sum := by
  cases es with
  | nil => exact (he rfl).elim
  | cons e es =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith [h e, weights_lower f es h]

theorem cube_budgets (B : Vertex → Coord → ℝ) (hB : ∀ v j, 0 ≤ B v j)
    (budget : ∀ v, ∑ j, B v j = 1) (o : EId → Bool) :
    ¬ ∀ e, 1 <
      B (tagsLeft o e).1 (tagsLeft o e).2 + B (tagsRight o e).1 (tagsRight o e).2 := by
  intro he
  obtain ⟨es,_,hes,hnd,hcount⟩ := find_certificate o
  let f : Vertex × Coord → ℝ := fun a => B a.1 a.2
  let L := labels es o
  let U := vertexSupport L
  have hUpper : L.toFinset.sum f ≤ (es.length:ℝ) := by
    calc
      _ ≤ (U ×ˢ (univ : Finset Coord)).sum f := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha
          rw [Finset.mem_product]
          refine ⟨?_,mem_univ _⟩
          apply List.mem_toFinset.mpr
          exact List.mem_map.mpr ⟨a,List.mem_toFinset.mp ha,rfl⟩
        · intro a _ _
          exact hB a.1 a.2
      _ = (U.card:ℝ) := by rw [Finset.sum_product]; simp [budget]
      _ = _ := by exact_mod_cast hcount
  have hLower := weights_strict (fun e => f (tagsLeft o e) + f (tagsRight o e)) hes he
  rw [← label_sum es o f, list_sum_to_set f hnd] at hLower
  exact (not_lt_of_ge hUpper) hLower

/-! ## Turning fourteen hypothesized unit vectors into an impossible cube -/

def deficit (x : Vec) (j : Coord) : ℝ := 1-2*|x j|

lemma deficit_budget {x : Vec} (h : norm x = 1) : ∑ j, deficit x j = 1 := by
  unfold deficit
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ - 2*norm x = 1
  rw [h]
  norm_num

lemma min_deficit (a b : ℝ) :
    2*min a b = 1-max (1-2*a) (1-2*b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h,max_eq_right (by linarith)]
    ring

lemma cube_gap (Y : Vertex → Vec) (hu : ∀ v, norm (Y v)=1)
    (hc : ∀ v, center v (Y v)) (e : EId) :
    dist (Y (edgeLeft e)) (Y (edgeRight e)) =
      max (deficit (Y (edgeLeft e)) (other1 e)) (deficit (Y (edgeRight e)) (other1 e)) +
      max (deficit (Y (edgeLeft e)) (other2 e)) (deficit (Y (edgeRight e)) (other2 e)) := by
  let X := Y (edgeLeft e)
  let Z := Y (edgeRight e)
  have hz : |X (direction e)-Z (direction e)| = |X (direction e)|+|Z (direction e)| :=
    diffSide_abs (cube_sign_flips e) ((hc _ _).2) ((hc _ _).2)
  have ha : ∀ j : Coord, j ≠ direction e →
      |X j-Z j| = |X j|+|Z j|-2*min (|X j|) (|Z j|) := by
    intro j hj
    have hy : positiveSide (faceSign (edgeLeft e) j) (Z j) := by
      rw [cube_sign_keeps e j hj]
      exact (hc _ _).2
    rw [sameSide_abs ((hc _ _).2) hy,abs_sub_gap]
  have htX : |X (direction e)|+|X (other1 e)|+|X (other2 e)|=1 := by
    have hh := hu (edgeLeft e)
    unfold norm at hh
    rw [sum_axes _ (direction e)] at hh
    exact hh
  have htZ : |Z (direction e)|+|Z (other1 e)|+|Z (other2 e)|=1 := by
    have hh := hu (edgeRight e)
    unfold norm at hh
    rw [sum_axes _ (direction e)] at hh
    exact hh
  change dist X Z = max (deficit X (other1 e)) (deficit Z (other1 e)) +
    max (deficit X (other2 e)) (deficit Z (other2 e))
  rw [dist,norm,sum_axes _ (direction e)]
  change |X (direction e)-Z (direction e)| + |X (other1 e)-Z (other1 e)| +
    |X (other2 e)-Z (other2 e)| = _
  rw [hz,ha _ (other1_ne e),ha _ (other2_ne e)]
  unfold deficit
  linarith [min_deficit (|X (other1 e)|) (|Z (other1 e)|),
    min_deficit (|X (other2 e)|) (|Z (other2 e)|)]

lemma choose_different {B : Vertex → Coord → ℝ}
    (hn : ∀ v i, 0 ≤ B v i) (hB : ∀ v, (∑ j, B v j)=1) (e : EId)
    (H : 1 <
      max (B (edgeLeft e) (other1 e)) (B (edgeRight e) (other1 e)) +
      max (B (edgeLeft e) (other2 e)) (B (edgeRight e) (other2 e))) :
    1 < B (edgeLeft e) (other1 e) + B (edgeRight e) (other2 e) ∨
      1 < B (edgeLeft e) (other2 e) + B (edgeRight e) (other1 e) := by
  have hv (v : Vertex) : B v (other1 e)+B v (other2 e) ≤ 1 := by
    have h := hB v
    rw [sum_axes _ (direction e)] at h
    change B v (direction e)+B v (other1 e)+B v (other2 e) = 1 at h
    linarith [hn v (direction e)]
  rcases le_total (B (edgeLeft e) (other1 e)) (B (edgeRight e) (other1 e)) with h₁ | h₁
  · rw [max_eq_right h₁] at H
    rcases le_total (B (edgeLeft e) (other2 e)) (B (edgeRight e) (other2 e)) with h₂ | h₂
    · rw [max_eq_right h₂] at H
      exact (not_lt_of_ge (hv (edgeRight e)) H).elim
    · rw [max_eq_left h₂] at H
      exact Or.inr (by linarith)
  · rw [max_eq_left h₁] at H
    rcases le_total (B (edgeLeft e) (other2 e)) (B (edgeRight e) (other2 e)) with h₂ | h₂
    · rw [max_eq_right h₂] at H
      exact Or.inl H
    · rw [max_eq_left h₂] at H
      exact (not_lt_of_ge (hv (edgeLeft e)) H).elim

/-- No 14 real unit vectors have all Manhattan distances strictly larger than one. -/
theorem no_fourteen (X : Fin 14 → Vec) (hu : ∀ i, norm (X i)=1) :
    ¬ ∀ i j, i ≠ j → 1 < dist (X i) (X j) := by
  intro hs
  obtain ⟨Y,hY,hc,hsep⟩ := obtain_centers X hu hs
  let B := fun v => deficit (Y v)
  have hB : ∀ v i, 0 ≤ B v i := by
    intro v i
    change 0 ≤ 1-2*|Y v i|
    linarith [(hc v i).1]
  have ht : ∀ v, (∑ j, B v j)=1 := fun v => deficit_budget (hY v)
  let o : EId → Bool := fun e =>
    decide (1 < B (edgeLeft e) (other1 e)+B (edgeRight e) (other2 e))
  apply cube_budgets B hB ht o
  intro e
  have h := hsep (edgeLeft e) (edgeRight e) (edge_distinct e)
  rw [cube_gap Y hY hc e] at h
  have hh := choose_different hB ht e h
  by_cases hp : 1 < B (edgeLeft e) (other1 e)+B (edgeRight e) (other2 e)
  · simp [tagsLeft,tagsRight,o,hp]
  · simpa [tagsLeft,tagsRight,o,hp] using hh.resolve_left hp

def raw : Fin 13 → Coord → ℤ :=
  ![![100,0,0],![-100,0,0],![0,100,0],![0,-100,0],![0,0,100],![0,0,-100],
    ![47,-4,49],![-6,-49,45],![-49,8,43],![-4,47,-49],![-49,-6,-45],![8,-49,-43],![49,49,2]]

def rawNorm (v : Coord → ℤ) : ℤ := ∑ i, |v i|
def rawDist (a b : Coord → ℤ) : ℤ := ∑ i, |a i-b i|

lemma raw_unit : ∀ i : Fin 13, rawNorm (raw i) = 100 := by decide

lemma raw_separated : ∀ i j : Fin 13, i ≠ j → 100 < rawDist (raw i) (raw j) := by decide

/-- Robins and Salowe's integer example, divided by 100. -/
def shell (i : Fin 13) : Vec := scale (1/100) (fun j => (raw i j : ℝ))

theorem shell_unit (i : Fin 13) : norm (shell i) = 1 := by
  have hRaw : norm (fun j => (raw i j : ℝ)) = ((rawNorm (raw i) : ℤ):ℝ) := by
    unfold norm rawNorm
    push_cast
    rfl
  rw [shell, norm_scale, hRaw, raw_unit, abs_of_pos (by norm_num : (0:ℝ)<1/100)]
  norm_num

theorem shell_separated {i j : Fin 13} (h : i ≠ j) : 1 < dist (shell i) (shell j) := by
  have hp : (100:ℝ) < ((rawDist (raw i) (raw j) : ℤ):ℝ) := by exact_mod_cast raw_separated i j h
  have hP : dist (fun k => (raw i k : ℝ)) (fun k => (raw j k : ℝ)) =
      ((rawDist (raw i) (raw j) : ℤ):ℝ) := by
    unfold dist norm sub rawDist
    push_cast
    rfl
  have hf : sub (shell i) (shell j) =
      scale (1/100) (sub (fun k => (raw i k : ℝ)) (fun k => (raw j k : ℝ))) := by
    funext k
    unfold shell scale sub
    ring
  rw [dist,hf,norm_scale,← dist,hP,abs_of_pos (by norm_num : (0:ℝ)<1/100)]
  linarith

theorem packing_upper {n : ℕ} (X : Fin n → Vec) (hu : ∀ i, norm (X i)=1)
    (hs : ∀ i j, i ≠ j → 1 < dist (X i) (X j)) : n ≤ 13 := by
  by_contra! hn
  let f : Fin 14 → Fin n := Fin.castLE (by omega)
  apply no_fourteen (fun i => X (f i)) (fun i => hu (f i))
  intro i j hnij
  apply hs
  intro h
  exact hnij (Fin.ext (congrArg (fun z : Fin n => z.val) h))

theorem strict_hadwiger_exact :
    (∃ X : Fin 13 → Vec, (∀ i, norm (X i)=1) ∧ (∀ i j, i ≠ j → 1 < dist (X i) (X j))) ∧
    ∀ (n : ℕ) (X : Fin n → Vec), (∀ i, norm (X i)=1) →
      (∀ i j, i ≠ j → 1 < dist (X i) (X j)) → n ≤ 13 := by
  exact ⟨⟨shell,shell_unit,fun _ _ => shell_separated⟩,fun _ => packing_upper⟩

#print axioms ManhattanMST.finite_cube_check
#print axioms ManhattanMST.no_fourteen
#print axioms ManhattanMST.strict_hadwiger_exact

end
end ManhattanMST
