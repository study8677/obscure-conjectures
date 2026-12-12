import DivisorFold

namespace DivisorFold

theorem div_pos_of_dvd (n d : Nat) (hn : 0<n) (D : d∣n) : 0<d := by
  obtain ⟨t,e⟩ := D
  cases d with
  | zero => simp at e; omega
  | succ d => omega

theorem partner (n d : Nat) (hn : 0<n) (D : d∣n) :
    0<n/d ∧ (n/d)∣n ∧ d*(n/d)=n := by
  have d0 := div_pos_of_dvd n d hn D
  obtain ⟨t,e⟩ := D
  have h := paired_quotient n d t e.symm d0
  rw [h]
  exact ⟨by cases t <;> simp_all,⟨d,by simpa [Nat.mul_comm] using e⟩,e.symm⟩

theorem partner_order (n a b : Nat) (hn : 0<n) (A : a∣n) (B : b∣n) :
    a<b ↔ n/b<n/a := by
  have pa := partner n a hn A
  have pb := partner n b hn B
  constructor
  · intro lt
    apply Classical.byContradiction
    intro no
    have h : n/a ≤ n/b := by omega
    have e := Nat.mul_le_mul_left a h
    have f := Nat.mul_lt_mul_of_pos_right lt pb.1
    rw [pa.2.2] at e; rw [pb.2.2] at f
    omega
  · intro lt
    apply Classical.byContradiction
    intro no
    have h : b≤a := by omega
    have e := Nat.mul_le_mul_right (n/b) h
    have f := Nat.mul_lt_mul_of_pos_left lt (div_pos_of_dvd n a hn A)
    rw [pb.2.2] at e; rw [pa.2.2] at f
    omega

theorem index_bounds (n r d : Nat) (hn : 0<n) (C : Cut n r) (O : OddDiv n d) :
    0<index n r d ∧ index n r d≤2*r := by
  have S := odddiv_image n r d hn C O
  rcases S with l|⟨s,s0,sr,sd,ns,e⟩
  · have k0 := l.1.1
    have le := l.2
    omega
  · omega

theorem index_right (n r d : Nat) (hn : 0<n) (C : Cut n r) (O : OddDiv n d)
    (dr : r<d) : 2*(n/d)≤r := by
  have pt := partner n d hn O.2.1
  exact (left_down_image n r (n/d) d pt.1 O.1
      (by simpa [Nat.mul_comm] using pt.2.2) O.2.2 C).mpr dr

theorem index_order (n r a b : Nat) (hn : 0<n) (C : Cut n r)
    (A : OddDiv n a) (B : OddDiv n b) (lt : a<b) :
    index n r a < index n r b := by
  have p := (partner_order n a b hn A.2.1 B.2.1).mp lt
  by_cases ar : a≤r <;> by_cases br : b≤r
  · simpa [index,ar,br] using lt
  · have Ib := index_right n r b hn C B (by omega)
    simp only [index,ite_eq_left ar,ite_eq_right br]
    omega
  · omega
  · have Ia := index_right n r a hn C A (by omega)
    have Ib := index_right n r b hn C B (by omega)
    simp only [index,ite_eq_right ar,ite_eq_right br]
    omega

def First (n d : Nat) : Prop := ∀ e, e∣n → e<d → 2*e<d

theorem left_zero_gap (n d : Nat) (L : List Nat) (H : ∀ e,e∈L ↔ e∣n)
    (hd : 0<d) : width L (d-1)=0 ↔ First n d := by
  have W := width_nonneg L (d-1)
  constructor
  · intro Z e he E
    apply Classical.byContradiction
    intro bad
    have pos := (width_positive L (d-1)).mpr ⟨e,(H e).mpr he,by omega,by omega⟩
    omega
  · intro F
    apply Classical.byContradiction
    intro bad
    have pos : 0<width L (d-1) := by omega
    obtain ⟨e,em,el,er⟩ := (width_positive L _).mp pos
    have b := F e ((H e).mp em) (by omega)
    omega

theorem right_zero_gap (n d t : Nat) (L : List Nat) (hn : 0<n)
    (H : ∀ e,e∈L ↔ e∣n) (D : d∣n) (T : n/d=t) :
    width L (2*t)=0 ↔ First n d := by
  subst t
  have W := width_nonneg L (2*(n/d))
  have pa := partner n d hn D
  constructor
  · intro Z e he le
    apply Classical.byContradiction
    intro bad
    have pb := partner n e hn he
    have o := (partner_order n e d hn he D).mp le
    have p (z : 2*(n/d)<n/e) : 2*e<d :=
      (reciprocal_gap e d (n/e) (n/d) (div_pos_of_dvd n e hn he) pa.1
        (pb.2.2.trans pa.2.2.symm)).mpr z
    have pos := (width_positive L (2*(n/d))).mpr
      ⟨n/e,(H _).mpr pb.2.1,by omega,by omega⟩
    omega
  · intro F
    apply Classical.byContradiction
    intro bad
    have pos : 0<width L (2*(n/d)) := by omega
    obtain ⟨s,sm,sl,sh⟩ := (width_positive L _).mp pos
    have sd := (H s).mp sm
    have ps := partner n s hn sd
    have ns : n/(n/s)=s :=
      paired_quotient n (n/s) s (by simpa [Nat.mul_comm] using ps.2.2) ps.1
    have sb : n/s<d := (partner_order n (n/s) d hn ps.2.1 D).mpr (by rw [ns]; omega)
    have f := F (n/s) ps.2.1 sb
    have x := (reciprocal_gap (n/s) d s (n/d) ps.1 pa.1
      ((by simpa [Nat.mul_comm] using ps.2.2 : (n/s)*s=n).trans pa.2.2.symm)).mp f
    omega

theorem prev_zero_matches (n r d : Nat) (L : List Nat) (hn : 0<n)
    (C : Cut n r) (H : ∀ e,e∈L ↔ e∣n) (O : OddDiv n d) :
    folded L r (index n r d-1)=0 ↔ width L (d-1)=0 := by
  rw [left_zero_gap n d L H O.1]
  by_cases dr : d≤r
  · rw [index,ite_eq_left dr,folded,ite_eq_left (by omega : d-1≤r)]
    exact left_zero_gap n d L H O.1
  · have p := index_right n r d hn C O (by omega)
    rw [index,ite_eq_right dr,folded,ite_eq_right (by omega :
      ¬(2*r+2-2*(n/d)-1≤r))]
    have e : 2*r+1-(2*r+2-2*(n/d)-1)=2*(n/d) := by omega
    rw [e]
    exact right_zero_gap n d (n/d) L hn H O.2.1 rfl

def divisors (n : Nat) : List Nat :=
  (List.range (n+1)).filter (fun d=>decide (d∣n))

theorem mem_divisors (n d : Nat) (hn : 0<n) : d∈divisors n ↔ d∣n := by
  simp only [divisors,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun hd=>⟨by have Q := Nat.le_of_dvd hn hd; omega,hd⟩⟩

theorem divisors_sorted (n : Nat) : (divisors n).Pairwise (·<·) :=
  List.pairwise_lt_range.filter _

theorem divisors_nodup (n : Nat) : (divisors n).Nodup :=
  (divisors_sorted n).imp Nat.ne_of_lt

def odds (n : Nat) : List Nat :=
  (divisors n).filter (fun d=>decide (d%2=1))

theorem mem_odds (n d : Nat) (hn : 0<n) : d∈odds n ↔ OddDiv n d := by
  simp only [odds,List.mem_filter,decide_eq_true_eq,mem_divisors n d hn,OddDiv]
  exact ⟨fun ⟨h,e⟩=>⟨div_pos_of_dvd n d hn h,h,e⟩,fun h=>h.2⟩

def rises (L : List Nat) (r : Nat) : List Nat :=
  ((List.range (2*r+1)).filter (fun k=>decide (0<k ∧ folded L r (k-1)<folded L r k)))

theorem mem_rises (L : List Nat) (r k : Nat) :
    k∈rises L r ↔ (0<k ∧ k≤2*r ∧ folded L r (k-1)<folded L r k) := by
  simp only [rises,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

theorem sorted_same_nat (A B : List Nat) (sa : A.Pairwise (·<·)) (sb : B.Pairwise (·<·))
    (m : ∀ x,x∈A ↔ x∈B) : A=B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons h S =>
      have X := (m h).mpr (by simp)
      contradiction
  | cons a A ih =>
    cases B with
    | nil =>
      have X := (m a).mp (by simp)
      contradiction
    | cons b B =>
      have ta := List.pairwise_cons.mp sa
      have tb := List.pairwise_cons.mp sb
      have ab : a=b := by
        by_cases eq : a=b
        · exact eq
        · have Ba := (List.mem_cons.mp ((m a).mp (by simp))).resolve_left eq
          have Ab := (List.mem_cons.mp ((m b).mpr (by simp))).resolve_left (Ne.symm eq)
          exact False.elim (Nat.lt_asymm (ta.1 b Ab) (tb.1 a Ba))
      subst b
      congr 1
      apply ih B ta.2 tb.2
      intro x
      constructor
      · intro E
        exact (List.mem_cons.mp ((m x).mp (List.mem_cons_of_mem _ E))).resolve_left
          (fun F=>Nat.ne_of_gt (ta.1 x E) F)
      · intro E
        exact (List.mem_cons.mp ((m x).mpr (List.mem_cons_of_mem _ E))).resolve_left
          (fun F=>Nat.ne_of_gt (tb.1 x E) F)

theorem exact_sorted_rises (n r : Nat) (hn : 0<n) (C : Cut n r) :
    (odds n).map (index n r)=rises (divisors n) r := by
  have H := fun d=>mem_divisors n d hn
  have nd := divisors_nodup n
  apply sorted_same_nat _ _
  · rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ ((divisors_sorted n).filter _)
    intro a b ha hb lt
    exact index_order n r a b hn C ((mem_odds n a hn).mp ha) ((mem_odds n b hn).mp hb) lt
  · exact List.pairwise_lt_range.filter _
  · intro k
    constructor
    · intro hk
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
      have O := (mem_odds n d hn).mp hd
      have ⟨p,b⟩ := index_bounds n r d hn C O
      exact (mem_rises _ _ _).mpr ⟨p,b,
        (folded_up_iff n r _ _ hn p b nd H).mpr (odddiv_image n r d hn C O)⟩
    · intro hk
      have ⟨p,b,h⟩ := (mem_rises _ _ _).mp hk
      have S := (folded_up_iff n r k _ hn p b nd H).mp h
      obtain ⟨d,O,I⟩ := image_onto n r k hn C S
      exact List.mem_map.mpr ⟨d,(mem_odds n d hn).mpr O,I⟩

def gapFlag (L : List Nat) (d : Nat) : Bool :=
  decide (width L (d-1)=0)

def runFlag (L : List Nat) (r k : Nat) : Bool :=
  decide (folded L r (k-1)=0)

theorem exact_flags (n r : Nat) (hn : 0<n) (C : Cut n r) :
    (odds n).map (gapFlag (divisors n)) =
      (rises (divisors n) r).map (runFlag (divisors n) r) := by
  rw [← exact_sorted_rises n r hn C,List.map_map]
  apply List.map_congr_left
  intro d hd
  have E := prev_zero_matches n r d (divisors n) hn C (fun e=>mem_divisors n e hn)
      ((mem_odds n d hn).mp hd)
  simp only [Function.comp_apply,gapFlag,runFlag]
  simp only [E]

/-- Read block counts from the flags on counted objects.
A true flag begins a new block; false continues the current block. -/
def countRuns : Nat → List Bool → List Nat
  | z,[] => if z=0 then [] else [z]
  | z,false::l => countRuns (z+1) l
  | z,true::l => if z=0 then countRuns 1 l else z::countRuns 1 l

def divisorRow (n : Nat) : List Nat :=
  countRuns 0 ((odds n).map (gapFlag (divisors n)))

def geometricRowAt (n r : Nat) : List Nat :=
  countRuns 0 ((rises (divisors n) r).map (runFlag (divisors n) r))

/-- Equality of every entry of every row, including the number of parts. -/
theorem equal_rows (n r : Nat) (hn : 0<n) (C : Cut n r) :
    divisorRow n=geometricRowAt n r := by
  unfold divisorRow geometricRowAt
  rw [exact_flags n r hn C]

end DivisorFold
