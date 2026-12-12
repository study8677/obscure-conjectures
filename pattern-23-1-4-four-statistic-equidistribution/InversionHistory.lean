import InversionStep

namespace PoweredCatalan.InversionGrowth

/-- An indexed Callan growth word. The second index is the root degree.
An internal node picks one of the b possible intervals yielding new degree b;
the selection a is its reversed, zero-based start index. -/
inductive History : Nat → Nat → Type where
  | empty : History 0 0
  | leaf {n k : Nat} (prev : History n k) : History (n+1) (k+1)
  | wrap {n k : Nat} (prev : History n k) (a b : Nat)
      (hab : a<b) (hb : b≤k) : History (n+1) b

def History.code : {n k : Nat} → History n k → Seq
  | _,_,.empty => fun _ => 0
  | _,_,.leaf p => grow p.code (fun _ => false)
  | n+1,_,.wrap p a b _ _ => grow p.code (markFor n p.code a b)

def History.score : {n k : Nat} → History n k → Nat
  | _,_,.empty => 0
  | n+1,_,.leaf p => if n=0 then 1 else p.score
  | n+1,_,@History.wrap _ k p a b _ _ =>
      (if n=0 then 1 else p.score) + if b<k ∨ a+1=k then 1 else 0

theorem History.degree_code {n k : Nat} (t : History n k) :
    (zeros n t.code).length=k := by
  induction t with
  | empty => simp [History.code,zeros]
  | leaf p ih => simp [History.code,zeros_count_grow,ih]
  | wrap p a b hab hb ih =>
    exact zeros_count_markFor _ _ a b hab (by rwa [ih])

theorem History.bounded_code {n k : Nat} (t : History n k) :
    Bounded n t.code := by
  induction t with
  | empty => intro i hi; omega
  | leaf p ih => exact bounded_grow _ _ _ ih
  | wrap p a b hab hb ih => exact bounded_grow _ _ _ ih

theorem History.avoid_code {n k : Nat} (t : History n k) : Avoid n t.code := by
  induction t with
  | empty => intro i j k hi hj hk; omega
  | leaf p ih => exact avoid_grow _ _ _ ih (leafLegal _ _)
  | wrap p a b hab hb ih =>
    exact avoid_grow _ _ _ ih (markFor_legal _ _ a b hab (by rwa [p.degree_code]))

theorem History.records_code {n k : Nat} (t : History n k) :
    recordCount n t.code=t.score := by
  induction t with
  | empty => simp [recordCount,History.score]
  | leaf p ih =>
    have h := moveRecord_bounded _ p.code .leaf p.bounded_code
    simpa [History.code,History.score,Move.increment,Move.mask,ih] using h
  | wrap p a b hab hb ih =>
    have h := moveRecord_bounded _ p.code (.wrap a b hab (by rwa [p.degree_code])) p.bounded_code
    simpa [History.code,History.score,Move.increment,Move.mask,p.degree_code,ih] using h

theorem SameOn.zeros {n : Nat} {e f : Seq} (h : SameOn n e f) : zeros n e=zeros n f := by
  unfold PoweredCatalan.InversionGrowth.zeros
  apply List.filter_congr
  intro i hi
  rw [h i (List.mem_range.mp hi)]

theorem SameOn.symm {n : Nat} {e f : Seq} (h : SameOn n e f) : SameOn n f e :=
  fun i hi => (h i hi).symm

theorem SameOn.trans {n : Nat} {e f g : Seq}
    (h : SameOn n e f) (h' : SameOn n f g) : SameOn n e g :=
  fun i hi => (h i hi).trans (h' i hi)

theorem grow_agree {n : Nat} {e f : Seq} (h : SameOn n e f)
    (p q : Nat → Bool) (marks : ∀ i<n, e i=0 → p i=q i) :
    SameOn (n+1) (grow e p) (grow f q) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    have hr := h i (by omega)
    by_cases z : e i=0
    · have hf : f i=0 := hr.symm.trans z
      have he := marks i (by omega) z
      simp [grow,growTail,z,hf,he]
    · have hf : f i≠0 := hr ▸ z
      simp [grow,growTail,hf,hr]

theorem grow_leaf_agree {n : Nat} {e f : Seq} (h : SameOn n e f) :
    SameOn (n+1) (grow e (fun _ => false)) (grow f (fun _ => false)) :=
  grow_agree h _ _ (fun _ _ _ => rfl)

theorem grow_markFor_agree {n : Nat} {e f : Seq} (h : SameOn n e f)
    (a b : Nat) :
    SameOn (n+1) (grow e (markFor n e a b)) (grow f (markFor n f a b)) := by
  apply grow_agree h
  intro i hi _
  simp only [markFor,h.zeros,h i hi]

/-- Surjectivity on finite inversion-sequence coordinates, with the correct
root-degree fiber. -/
theorem history_complete (n : Nat) (f : Seq) (hB : Bounded n f) (hA : Avoid n f) :
    ∃ t : History n (zeros n f).length, SameOn n t.code f := by
  induction n generalizing f with
  | zero =>
    have hz : (zeros 0 f).length=0 := by simp [zeros]
    rw [hz]
    exact ⟨.empty,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (shrink f) (bounded_shrink n f hB) (avoid_shrink n f hA)
    obtain ⟨m,hm⟩ := complete_move n f hB hA
    have hz := hm.zeros
    have md := moveDegree n (shrink f) m
    rw [hz] at md
    cases m with
    | leaf =>
      simp only [Move.nextDegree] at md
      rw [md]
      exact ⟨.leaf p,(grow_leaf_agree hp).trans hm⟩
    | wrap a b hab hb =>
      simp only [Move.nextDegree] at md
      rw [md]
      exact ⟨.wrap p a b hab hb,(grow_markFor_agree hp a b).trans hm⟩

def History.word : {n k : Nat} → History n k → List (Option (Nat × Nat))
  | _,_,.empty => []
  | _,_,.leaf p => none :: p.word
  | _,_,.wrap p a b _ _ => some (a,b) :: p.word

theorem shrink_same {n : Nat} {e f : Seq} (h : SameOn (n+1) e f) :
    SameOn n (shrink e) (shrink f) := by
  intro j hj
  unfold shrink
  rw [h (j+1) (by omega)]

/-- Injectivity on actual chronological choices, independent of proof fields. -/
theorem History.word_unique {n k : Nat} (t : History n k) {d : Nat} (u : History n d)
    (h : SameOn n t.code u.code) : t.word=u.word := by
  induction t generalizing d with
  | empty => cases u; rfl
  | @leaf n k p ih =>
    cases u with
    | leaf q =>
      have old := shrink_same h
      simp only [History.code,shrink_grow] at old
      exact congrArg (List.cons none) (ih q old)
    | wrap q a _ ha hb =>
      have old := shrink_same h
      simp only [History.code,shrink_grow] at old
      have hp : d≤(zeros n p.code).length := by rw [old.zeros,q.degree_code]; exact hb
      have same := h.trans (grow_markFor_agree old.symm a d)
      have bad := move_unique n p.code .leaf (.wrap a d ha hp) same
      cases bad
  | @wrap n k p a b hab hb ih =>
    cases u with
    | leaf q =>
      have old := shrink_same h
      simp only [History.code,shrink_grow] at old
      have hp : b≤(zeros n p.code).length := by rwa [p.degree_code]
      have same := h.trans (grow_leaf_agree old.symm)
      have bad := move_unique n p.code (.wrap a b hab hp) .leaf same
      cases bad
    | wrap q a' _ ha' hb' =>
      have old := shrink_same h
      simp only [History.code,shrink_grow] at old
      have hp : b≤(zeros n p.code).length := by rwa [p.degree_code]
      have hp' : d≤(zeros n p.code).length := by rw [old.zeros,q.degree_code]; exact hb'
      have same := h.trans (grow_markFor_agree old.symm a' d)
      have both := move_unique n p.code (.wrap a b hab hp) (.wrap a' d ha' hp') same
      have tail := ih q old
      cases both
      exact congrArg (List.cons (some (a,b))) tail

end PoweredCatalan.InversionGrowth
