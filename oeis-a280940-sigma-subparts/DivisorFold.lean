import Std

namespace DivisorFold

def Cut (n r : Nat) : Prop := r*(r+1)≤2*n ∧ 2*n<(r+1)*(r+2)

theorem triangular_monotone (a b : Nat) (h : a≤b) : a*(a+1)≤b*(b+1) :=
  Nat.mul_le_mul h (by omega)

theorem triangular_spec (n r k : Nat) (C : Cut n r) :
    k≤r ↔ k*(k+1)≤2*n := by
  constructor
  · intro H
    exact Nat.le_trans (triangular_monotone k r H) C.1
  · intro H
    apply Classical.byContradiction; intro bad
    have E := triangular_monotone (r+1) k (by omega)
    apply Nat.not_le_of_lt C.2
    exact Nat.le_trans E H

theorem cut_divisor (n r d t : Nat) (hd : 0<d) (ht : d*t=n)
    (C : Cut n r) : d≤r ↔ d<2*t := by
  rw [triangular_spec n r d C,← ht]
  have eq : 2*(d*t)=d*(2*t) := by ac_rfl
  rw [eq]
  constructor
  · intro H
    have can := Nat.le_of_mul_le_mul_left H hd
    omega
  · intro H
    exact Nat.mul_le_mul_left d (by omega)

theorem cut_double (n r d t : Nat) (hd : 0<d) (ht : d*t=n)
    (C : Cut n r) : 2*d≤r ↔ 2*d<t := by
  rw [triangular_spec n r (2*d) C,← ht,← Nat.mul_assoc 2 d t]
  constructor
  · intro H
    have can := Nat.le_of_mul_le_mul_left H (by omega : 0<2*d)
    omega
  · intro H
    exact Nat.mul_le_mul_left (2*d) (by omega)

theorem active_pair (n r d t : Nat) (hd : 0<d) (ht : d*t=n)
    (C : Cut n r) : (d≤r ∧ r<2*d) ↔ (d<2*t ∧ t≤2*d) := by
  have H := cut_divisor n r d t hd ht C
  have Q := cut_double n r d t hd ht C
  constructor <;> intro h <;> omega

theorem left_down_image (n r d t : Nat) (hd : 0<d) (ht0 : 0<t)
    (ht : d*t=n) (odd : t%2=1) (C : Cut n r) :
    2*d≤r ↔ r<t := by
  have H := cut_double n r d t hd ht C
  have Q := cut_divisor n r t d ht0 (by simpa [Nat.mul_comm] using ht) C
  omega

theorem double_divisor_iff (n d t : Nat) (hd : 0<d) (ht : d*t=n) :
    2*d∣n ↔ 2∣t := by
  rw [←ht, Nat.mul_comm 2 d]
  constructor
  · rintro ⟨k, H⟩
    exact ⟨k, Nat.eq_of_mul_eq_mul_left hd (by simpa [Nat.mul_assoc] using H)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, (Nat.mul_assoc d 2 k).symm⟩

def OddDiv (n d : Nat) : Prop := 0<d ∧ d∣n ∧ d%2=1

def Start (n r k : Nat) : Prop :=
  (OddDiv n k ∧ k≤r) ∨
    ∃ s, 0<s ∧ 2*s≤r ∧ s∣n ∧ ¬2*s∣n ∧ k=2*r+2-2*s

def index (n r d : Nat) : Nat :=
  if d≤r then d else 2*r+2-2*(n/d)

theorem paired_quotient (n d t : Nat) (h : d*t=n) (d0 : 0<d) : n/d=t := by
  rw [←h,Nat.mul_comm,Nat.mul_div_cancel _ d0]

theorem odddiv_image (n r d : Nat) (hn : 0<n) (C : Cut n r) (H : OddDiv n d) :
    Start n r (index n r d) := by
  rcases H with ⟨d0,⟨t,ht⟩,odd⟩
  by_cases dr : d≤r
  · rw [index,ite_eq_left dr]
    exact Or.inl ⟨⟨d0,⟨t,ht⟩,odd⟩,dr⟩
  · have t0 : 0<t := Nat.pos_of_ne_zero (fun e=>by simp [e] at ht; omega)
    have dt : n/d=t := paired_quotient n d t ht.symm d0
    have hp : t*d=n := by simpa [Nat.mul_comm] using ht.symm
    have cut : 2*t≤r :=
      (left_down_image n r t d t0 d0 hp odd C).mpr (by omega)
    have ndv : ¬2*t∣n := by
      rw [double_divisor_iff n t d t0 hp]
      exact fun h=>by omega
    exact Or.inr ⟨t,t0,cut,⟨d,ht.trans (Nat.mul_comm _ _)⟩,ndv,by simp [index,dr,dt]⟩

theorem image_onto (n r k : Nat) (hn : 0<n) (C : Cut n r) (H : Start n r k) :
    ∃ d,OddDiv n d ∧ index n r d=k := by
  rcases H with l|⟨s,s0,sr,⟨d,sd⟩,ns,idx⟩
  · exact ⟨k,l.1,by simp [index,l.2]⟩
  · have d0 : 0<d := Nat.pos_of_ne_zero (fun e=>by simp [e] at sd; omega)
    rw [double_divisor_iff n s d s0 sd.symm] at ns
    have odd : d%2=1 := by omega
    have gt := (left_down_image n r s d s0 d0 sd.symm odd C).mp sr
    have dt : n/d=s := paired_quotient n d s (by simpa [Nat.mul_comm] using sd.symm) d0
    refine ⟨d,⟨d0,⟨s,sd.trans (Nat.mul_comm _ _)⟩,odd⟩,?_⟩
    simp [index,show ¬d≤r by omega,dt,idx]

theorem image_unique (n r a b : Nat) (hn : 0<n) (C : Cut n r)
    (A : OddDiv n a) (B : OddDiv n b)
    (E : index n r a=index n r b) : a=b := by
  by_cases ar : a≤r <;> by_cases br : b≤r
  · simpa [index,ar,br] using E
  · have M := odddiv_image n r b hn C B
    rcases M with l|⟨s,s0,sr,sd,ns,IX⟩
    · have I : index n r b=2*r+2-2*(n/b) := by simp [index,br]
      rcases B with ⟨b0,⟨t,ht⟩,odd⟩
      have t0 : 0<t := Nat.pos_of_ne_zero (fun e=>by simp [e] at ht; omega)
      have sr' := (left_down_image n r t b t0 b0
        (by simpa [Nat.mul_comm] using ht.symm) odd C).mpr (by omega)
      rw [paired_quotient n b t ht.symm b0] at I
      have bad := l.2
      omega
    · have z : index n r a=a := by simp [index,ar]
      omega
  · have a0 := A.1
    obtain ⟨t,ht⟩ := A.2.1
    have t0 : 0<t := Nat.pos_of_ne_zero (fun e=>by simp [e] at ht; omega)
    have M := (left_down_image n r t a t0 a0
        (by simpa [Nat.mul_comm] using ht.symm) A.2.2 C).mpr (by omega)
    rw [index,ite_eq_right ar,paired_quotient n a t ht.symm a0] at E
    have bb : index n r b=b := by simp [index,br]
    omega
  · obtain ⟨a0,⟨ta,ha⟩,ao⟩ := A
    obtain ⟨b0,⟨tb,hb⟩,bo⟩ := B
    have ta0 : 0<ta := Nat.pos_of_ne_zero (fun e=>by simp [e] at ha; omega)
    have tb0 : 0<tb := Nat.pos_of_ne_zero (fun e=>by simp [e] at hb; omega)
    have Ma := (left_down_image n r ta a ta0 a0
      (by simpa [Nat.mul_comm] using ha.symm) ao C).mpr (by omega)
    have Mb := (left_down_image n r tb b tb0 b0
      (by simpa [Nat.mul_comm] using hb.symm) bo C).mpr (by omega)
    simp only [index,ite_eq_right ar,ite_eq_right br,paired_quotient n a ta ha.symm a0,
      paired_quotient n b tb hb.symm b0] at E
    have eqt : ta=tb := by omega
    subst tb
    have q : a*ta=b*ta := ha.symm.trans hb
    exact Nat.eq_of_mul_eq_mul_right ta0 q

def cell (d k : Nat) : Int := if d≤k ∧ k<2*d then 1 else 0

def width (L : List Nat) (k : Nat) : Int := (L.map (fun d=>cell d k)).sum

def pointCount (L : List Nat) (f : Nat→Nat) (k : Nat) : Int :=
  (L.map (fun d=>(if f d=k then 1 else 0:Int))).sum

theorem cell_difference (d k : Nat) (D : 0<d) (K : 0<k) :
    cell d k-cell d (k-1)=(if d=k then 1 else 0)-(if 2*d=k then 1 else 0) := by
  unfold cell
  split <;> split <;> split <;> split <;> omega

theorem width_delta (L : List Nat) (k : Nat) (K : 0<k)
    (positive : ∀ d∈L,0<d) :
    width L k-width L (k-1)=pointCount L id k-pointCount L (2*·) k := by
  induction L with
  | nil => simp [width,pointCount]
  | cons d L ih =>
    have d0 := positive d (by simp)
    have el := ih (fun x xm=>positive x (List.mem_cons_of_mem _ xm))
    have eq := cell_difference d k d0 K
    simp only [width,pointCount,List.map_cons,List.sum_cons,id_eq] at *
    omega

theorem pointCount_nodup (L : List Nat) (f : Nat→Nat) (k : Nat)
    (nd : (L.map f).Nodup) :
    pointCount L f k=if k∈L.map f then 1 else 0 := by
  induction L with
  | nil => simp [pointCount]
  | cons x S ih =>
    have hh := List.nodup_cons.mp (show (f x::S.map f).Nodup from nd)
    have q := ih hh.2
    by_cases E : f x=k
    · simp [pointCount,List.mem_cons,E,show k∉S.map f from E ▸ hh.1,
        show (List.map (fun d=>if f d=k then (1:Int) else 0) S).sum=0 from by
          simpa [pointCount,E,show k∉S.map f from E ▸ hh.1] using q]
    · simpa [pointCount,List.mem_cons,E,Ne.symm E] using q

theorem mapped_double_nodup (L : List Nat) (nd : L.Nodup) : (L.map (2*·)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply nd.imp
  intro a b neq eq
  exact neq (by omega)

theorem divisor_width_delta (n k : Nat) (L : List Nat) (hn : 0<n) (K : 0<k)
    (nd : L.Nodup) (H : ∀ d, d∈L ↔ d∣n) :
    width L k-width L (k-1)=(if k∣n then 1 else 0)-
      (if k%2=0 ∧ k/2∣n then 1 else 0) := by
  have all (d : Nat) (h : d∈L) : 0<d := by
    obtain ⟨q,eq⟩ := (H d).mp h
    cases d with
    | zero => simp at eq; omega
    | succ d => omega
  have eq : k∈L.map (2*·) ↔ k%2=0 ∧ k/2∣n := by
    simp only [List.mem_map,H]
    constructor
    · rintro ⟨s,sd,sk⟩
      have e : k/2=s := by omega
      exact ⟨by omega,e.symm ▸ sd⟩
    · rintro ⟨ke,kd⟩
      exact ⟨k/2,kd,by omega⟩
  rw [width_delta L k K all, pointCount_nodup _ _ _ (by simpa using nd),
    pointCount_nodup _ _ _ (mapped_double_nodup L nd)]
  simp only [List.map_id,H,eq]

def folded (L : List Nat) (r k : Nat) : Int :=
  if k≤r then width L k else width L (2*r+1-k)

theorem increase_left_iff (n k : Nat) (L : List Nat) (hn : 0<n) (K : 0<k)
    (nd : L.Nodup) (H : ∀ d, d∈L ↔ d∣n) :
    (width L (k-1)<width L k) ↔ OddDiv n k := by
  have Z := divisor_width_delta n k L hn K nd H
  have e (ke : k%2=0) (kd : k∣n) : k/2∣n := by
    have eq : k=2*(k/2) := by omega
    exact Nat.dvd_trans ⟨2,by rw [Nat.mul_comm]; exact eq⟩ kd
  unfold OddDiv
  by_cases D : k∣n <;> by_cases P : k%2=0
  · simp [D,P,e P D] at Z
    omega
  · have NN : ¬(k%2=0 ∧ k/2∣n) := fun h=>P h.1
    simp [D,NN] at Z
    omega
  · by_cases M : k%2=0 ∧ k/2∣n <;> simp [D,M] at Z <;> omega
  · have NN : ¬(k%2=0 ∧ k/2∣n) := fun h=>P h.1
    simp [D,NN] at Z
    omega

theorem decrease_left_iff (n k : Nat) (L : List Nat) (hn : 0<n) (K : 0<k)
    (nd : L.Nodup) (H : ∀ d, d∈L ↔ d∣n) :
    (width L k<width L (k-1)) ↔ ∃ s, 0<s ∧ 2*s=k ∧ s∣n ∧ ¬2*s∣n := by
  have Z := divisor_width_delta n k L hn K nd H
  have E : (∃ s,0<s ∧ 2*s=k ∧ s∣n ∧ ¬2*s∣n) ↔
      (k%2=0 ∧ k/2∣n) ∧ ¬k∣n := by
    constructor
    · rintro ⟨s,s0,sk,sd,ns⟩
      have eq : k/2=s := by omega
      exact ⟨⟨by omega,eq.symm ▸ sd⟩,sk ▸ ns⟩
    · rintro ⟨⟨par,half⟩,no⟩
      have eq : 2*(k/2)=k := by omega
      exact ⟨k/2,by omega,eq,half,eq.symm ▸ no⟩
  rw [E]
  by_cases mk : k%2=0 ∧ k/2∣n <;> by_cases kd : k∣n <;>
    simp [mk,kd] at Z ⊢ <;> omega

theorem folded_up_iff (n r k : Nat) (L : List Nat) (hn : 0<n)
    (K : 0<k) (Kr : k≤2*r) (nd : L.Nodup) (H : ∀ d, d∈L ↔ d∣n) :
    (folded L r (k-1)<folded L r k) ↔ Start n r k := by
  by_cases kl : k≤r
  · rw [folded,folded,ite_eq_left (by omega : k-1≤r),ite_eq_left kl,
      increase_left_iff n k L hn K nd H]
    unfold Start
    constructor
    · exact fun E=>Or.inl ⟨E,kl⟩
    · intro E
      rcases E with l|⟨s,s0,sr,sd,ns,eq⟩
      · exact l.1
      · omega
  · by_cases j : k=r+1
    · rw [folded,folded,ite_eq_left (by omega : k-1≤r),ite_eq_right kl]
      have a : k-1=r := by omega
      have b : 2*r+1-k=r := by omega
      rw [a,b]
      unfold Start
      constructor
      · intro H
        omega
      · rintro (l|⟨s,s0,sr,sd,ns,eq⟩) <;> omega
    · rw [folded,folded,ite_eq_right (by omega : ¬k-1≤r),ite_eq_right kl]
      let s := 2*r+2-k
      have e1 : 2*r+1-k=s-1 := by unfold s; omega
      have e2 : 2*r+1-(k-1)=s := by unfold s; omega
      rw [e1,e2,decrease_left_iff n s L hn (by unfold s; omega) nd H]
      unfold Start
      constructor
      · rintro ⟨d,d0,de,dv,dnd⟩
        exact Or.inr ⟨d,d0,by unfold s at de; omega,dv,dnd,by unfold s at de; omega⟩
      · rintro (l|⟨d,d0,dr,dv,dnd,eq⟩)
        · omega
        · exact ⟨d,d0,by unfold s; omega,dv,dnd⟩

theorem width_nonneg (L : List Nat) (k : Nat) : 0≤width L k := by
  induction L with
  | nil => simp [width]
  | cons d L ih =>
    change 0≤cell d k+width L k
    unfold cell
    split <;> omega

theorem width_positive (L : List Nat) (k : Nat) :
    0<width L k ↔ ∃ d∈L,d≤k ∧ k<2*d := by
  induction L with
  | nil => simp [width]
  | cons d L ih =>
    have N := width_nonneg L k
    change 0<cell d k+width L k ↔ _
    unfold cell
    by_cases h : d≤k ∧ k<2*d
    · rw [ite_eq_left h]
      simp [h,show 0<1+width L k by omega]
    · rw [ite_eq_right h,Int.zero_add,ih]
      simp [List.mem_cons,h]

theorem complement_meets_fold_block (n r d t : Nat) (dt : d*t=n) (d0 : 0<d)
    (C : Cut n r) (H : d≤r ∧ r<2*d) :
    d≤2*t ∧ t≤2*d := by
  have E := (active_pair n r d t d0 dt C).mp H
  exact ⟨by omega,E.2⟩

theorem left_block_complement_right (n r d t : Nat) (dt : d*t=n)
    (d0 : 0<d) (t0 : 0<t) (C : Cut n r) (H : 2*d≤r) : r<t := by
  have h := (cut_double n r d t d0 dt C).mp H
  have cross := cut_divisor n r t d t0 (by simpa [Nat.mul_comm] using dt) C
  omega

theorem right_member_complement_left (n r d t : Nat) (dt : d*t=n)
    (d0 : 0<d) (t0 : 0<t) (C : Cut n r) (H : r<t) : d≤r := by
  have cross := cut_divisor n r t d t0 (by simpa [Nat.mul_comm] using dt) C
  have cor := cut_divisor n r d t d0 dt C
  omega

theorem reciprocal_gap (d e s t : Nat) (d0 : 0<d) (t0 : 0<t) (E : d*s=e*t) :
    2*d<e ↔ 2*t<s := by
  have K : (2*d)*t=d*(2*t) := by ac_rfl
  constructor
  · intro H
    have I := Nat.mul_lt_mul_of_pos_right H t0
    rw [K,← E] at I
    exact Nat.lt_of_mul_lt_mul_left I
  · intro H
    have I := Nat.mul_lt_mul_of_pos_left H d0
    rw [← K,E] at I
    exact Nat.lt_of_mul_lt_mul_right I

end DivisorFold
