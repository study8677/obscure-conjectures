import SupportGeometry

namespace A401089.UnlabelledChords
open Lean.Grind Std ComplexPair SupportFourier SupportGeometry OrderedRing

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_formula (a b : ComplexPair R) : dot a b=a.re*b.re+a.im*b.im := by
  unfold dot
  simp only [re_mul,re_conj,im_conj]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_symm (a b : ComplexPair R) : dot a b=dot b a := by
  simp only [dot_formula]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_sub (a b u : ComplexPair R) : dot (a-b) u=dot a u-dot b u := by
  simp only [dot_formula,re_sub,im_sub]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_neg_right (a b : ComplexPair R) : dot a (-b)= -dot a b := by
  have h1 : (-b).re= -b.re := rfl
  have h2 : (-b).im= -b.im := rfl
  simp only [dot_formula,h1,h2]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_rotate (u a b : ComplexPair R) (hu : norm u=1) :
    dot (u*a) (u*b)=dot a b := by
  simp only [dot_formula,re_mul,im_mul]
  unfold norm OrderedCircle.normSq at hu
  calc
    _ = (u.re*u.re+u.im*u.im)*(a.re*b.re+a.im*b.im) := by grind
    _ = _ := by rw [hu]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_conj (a : ComplexPair R) : norm (conj a)=norm a := by
  unfold norm OrderedCircle.normSq
  simp only [re_conj,im_conj]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_zero_right (a : ComplexPair R) : dot a 0=0 := by
  rw [dot_formula]
  change a.re*0+a.im*0=0
  grind

theorem norm_pos_of_ne_zero (a : ComplexPair R) (ha : a≠0) : 0<norm a := by
  have hn := OrderedCircle.norm_nonneg a.re a.im
  have hnz : norm a≠0 := fun hz => ha (zero_of_norm_zero a hz)
  change 0≤norm a at hn
  grind

theorem normals_parallel (d u v : ComplexPair R)
    (hd : d≠0) (hu : norm u=1) (hv : norm v=1)
    (h1 : dot d u=0) (h2 : dot d v=0) :
    v=u ∨ v= -u := by
  let d' := conj u*d
  let v' := conj u*v
  have hr : d'.re=0 := by
    change (conj u*d).re=0
    unfold dot at h1
    rw [CommSemiring.mul_comm]
    exact h1
  have hc : norm (conj u)=1 := (norm_conj _).trans hu
  have hdn : 0<norm d' := by
    change 0<norm (conj u*d)
    rw [norm_prod,hc]
    have hpos := norm_pos_of_ne_zero d hd
    grind
  have hdi : d'.im≠0 := by
    intro hz
    unfold norm OrderedCircle.normSq at hdn
    rw [hr,hz] at hdn
    grind
  have orth : dot d' v'=0 := (dot_rotate (conj u) d v hc).trans h2
  rw [dot_formula,hr] at orth
  have hvim : v'.im=0 := by grind
  have hvn : norm v'=1 := by
    change norm (conj u*v)=1
    rw [norm_prod,hc,hv]
    grind
  unfold norm OrderedCircle.normSq at hvn
  rw [hvim] at hvn
  have hh : (v'.re-1)*(v'.re+1)=0 := by grind
  have hh' : v'.re=1 ∨ v'.re= -1 := by grind
  have hc1 : u*conj u=1 := by rw [mul_conj,hu]; rfl
  have he : u*v'=v := by
    change u*(conj u*v)=v
    rw [← Semiring.mul_assoc,hc1,Semiring.one_mul]
  rcases hh' with hp|hm
  · left
    have hy : v'=1 := ext hp hvim
    rw [hy,Semiring.mul_one] at he
    exact he.symm
  · right
    have hy : v'= -1 := by
      apply ext hm
      change v'.im= -(0:R)
      grind
    rw [hy] at he
    grind

theorem positive_normal_unique (d q u v : ComplexPair R)
    (hd : d≠0) (hu : norm u=1) (hv : norm v=1)
    (h1 : dot d u=0) (h2 : dot d v=0)
    (hpu : 0<dot q u) (hpv : 0<dot q v) : u=v := by
  rcases normals_parallel d u v hd hu hv h1 h2 with h|h
  · exact h.symm
  · rw [h,dot_neg_right] at hpv
    grind

theorem radial_nonzero_support (u q w : ComplexPair R)
    (hu : norm u=1) (hq : q≠0) (hw : 0<w.im)
    (he : dot q u=dot (q*w) u) : dot q u≠0 := by
  intro h0
  have hn := norm_pos_of_ne_zero q hq
  have hdet : det q (q*w)≠0 := by
    rw [det_next]
    have hp := mul_pos hn hw
    grind
  have h1 : dot u q=dot 0 q := by
    rw [dot_symm u q,h0,dot_symm 0 q,dot_zero_right]
  have h2 : dot u (q*w)=dot 0 (q*w) := by
    rw [dot_symm u (q*w),← he,h0,dot_symm 0 (q*w),dot_zero_right]
  have hz := intersect_unique _ _ u 0 hdet h1 h2
  rw [hz] at hu
  change (0:R)*0+0*0=1 at hu
  grind

theorem onSegment_swap (a b x : ComplexPair R) :
    onSegment a b x → onSegment b a x := by
  rintro ⟨t,ht0,ht1,he⟩
  refine ⟨1-t,by grind,by grind,?_⟩
  rw [he]
  apply ext <;> simp only [affine,re_add,im_add,real_mul] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem half_turn_circleZ (P : Int → R × R) (M a : Int)
    (hM : P (M+M)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) :
    circleZ P (a+M)= -circleZ P a := by
  unfold circleZ
  rw [show a+M+(a+M)=(a+a)+(M+M) by omega,ha,hM,ofPair_mul]
  apply ext <;> change _ = -_ <;> simp only [re_mul,im_mul,ofPair] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem full_turn_circleZ (P : Int → R × R) (M a : Int)
    (hM : P (M+M)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) :
    circleZ P (a+2*M)=circleZ P a := by
  rw [show a+2*M=(a+M)+M by omega,half_turn_circleZ P M (a+M) hM ha,
    half_turn_circleZ P M a hM ha]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem flip_chord (P : Int → R × R) (M t e : Int)
    (hM : P (M+M)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) :
    circleZ P ((t+M)-(M-e))=circleZ P (t+e) ∧
    circleZ P ((t+M)+(M-e))=circleZ P (t-e) ∧
    circleZ P (t+M)= -circleZ P t ∧ circleZ P (M-e)= -circleZ P (-e) := by
  refine ⟨by congr 1; omega, ?_, half_turn_circleZ P M t hM ha, ?_⟩
  · rw [show t+M+(M-e)=t-e+2*M by omega,full_turn_circleZ P M _ hM ha]
  · rw [show M-e= -e+M by omega,half_turn_circleZ P M _ hM ha]


def OrientedChord (P : Int → R × R) (M : Int) (c q w : ComplexPair R)
    (t e : Int) : Prop :=
  (0<e ∧ e<M) ∧ t%2=e%2 ∧ (0<dot q (circleZ P t)) ∧
  onSegment (circleZ P (t-e)) (circleZ P (t+e)) (c+q) ∧
  onSegment (circleZ P (t-e)) (circleZ P (t+e)) (c+q*w)

theorem orient_raw_chord (P : Int → R × R) (M i l : Int)
    (h0 : P 0=(1,0)) (hM : P (M+M)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hi : 0≤i) (hil : i<l) (hl : l<M)
    (c q w : ComplexPair R) (hq : q≠0) (hw : 0<w.im)
    (hs0 : onSegment (circleZ P (2*i)) (circleZ P (2*l)) (c+q))
    (hs1 : onSegment (circleZ P (2*i)) (circleZ P (2*l)) (c+q*w)) :
    ∃ t e, OrientedChord P M c q w t e := by
  let t := i+l
  let e := l-i
  have he : 0<e ∧ e<M := by dsimp [e]; omega
  have hpar : t%2=e%2 := by dsimp [t,e]; omega
  have hL : t-e=2*i := by dsimp [t,e]; omega
  have hR : t+e=2*l := by dsimp [t,e]; omega
  rw [← hL,← hR] at hs0 hs1
  let u := circleZ P t
  have hn : norm u=1 := hu (t+t)
  have heq := chord_dot_values P h0 ha hu t e
  have pr0 := segment_preserves_line _ _ _ _ _ heq.1 heq.2 hs0
  have pr1 := segment_preserves_line _ _ _ _ _ heq.1 heq.2 hs1
  rw [dot_add] at pr0 pr1
  have hp : dot q u=dot (q*w) u := by change dot q (circleZ P t)=_; grind
  have hnz := radial_nonzero_support u q w hn hq hw hp
  by_cases hsign : 0<dot q u
  · exact ⟨t,e,he,hpar,hsign,hs0,hs1⟩
  · obtain ⟨fr,fl,fu,_⟩ := flip_chord P M t e hM ha
    have hp' : 0<dot q (circleZ P (t+M)) := by
      rw [fu,dot_neg_right]
      change dot q (circleZ P t)≠0 at hnz
      change ¬0<dot q (circleZ P t) at hsign
      grind
    refine ⟨t+M,M-e,⟨by omega,by omega⟩,by omega,hp',?_,?_⟩
    · rw [fr,fl]
      exact onSegment_swap _ _ _ hs0
    · rw [fr,fl]
      exact onSegment_swap _ _ _ hs1

theorem normals_rotate_consistently (q w u v : ComplexPair R)
    (hq : q≠0) (hw : norm w=1) (hwi : 0<w.im)
    (hu : norm u=1) (hv : norm v=1)
    (h1 : dot q u=dot (q*w) u) (h2 : dot (q*w) v=dot (q*w*w) v)
    (hp : 0<dot q u) (hp' : 0<dot (q*w) v) :
    v=w*u := by
  let d := q*w*w-q*w
  have hwp : w≠0 := by
    intro h
    have he := congrArg ComplexPair.im h
    change w.im=(0:R) at he
    grind
  have hq1 : q*w≠0 := by
    intro h
    exact (no_zero_divisors _ _ h).elim hq hwp
  have hd : d≠0 := by
    intro hz
    have hdet := det_next (q*w) w
    have hnorm := norm_pos_of_ne_zero (q*w) hq1
    have hpos := mul_pos hnorm hwi
    have he : q*w*w=q*w := by dsimp [d] at hz; grind
    have hz' : det (q*w) (q*w)=0 := by unfold det; grind
    rw [he,hz'] at hdet
    grind
  have hrot : norm (w*u)=1 := by rw [norm_prod,hw,hu]; grind
  have heq : d=w*(q*w-q) := by dsimp [d]; grind
  have hrot0 : dot d (w*u)=0 := by
    rw [heq,dot_rotate w (q*w-q) u hw,dot_sub]
    grind
  have h0 : dot d v=0 := by dsimp [d]; rw [dot_sub]; grind
  have hpos : 0<dot (q*w) (w*u) := by
    rw [CommSemiring.mul_comm q w,dot_rotate w q u hw]
    exact hp
  exact positive_normal_unique d (q*w) v (w*u) hd hv hrot h0 hrot0 hp' hpos

/-- A cyclic step of at most four returns the normal exponent to the
canonical residue class representative in [0,2n). -/
theorem anchor_shift (t n : Int) (hn : 0<n) :
    ∃ s k : Int, 0≤s ∧ s<2*n ∧ 0≤k ∧ k<5 ∧
      (∃ m : Int, t+2*n*k=s+10*n*m) ∧ s=t%(2*n) := by
  let D := 2*n
  let s := t%D
  let k := (-(t/D))%5
  have hD : 0<D := by dsimp [D]; omega
  have hs0 := Int.emod_nonneg t (show D≠0 by omega)
  have hs1 := Int.emod_lt_of_pos t hD
  have hk0 := Int.emod_nonneg (-(t/D)) (show (5:Int)≠0 by decide)
  have hk1 := Int.emod_lt_of_pos (-(t/D)) (show (0:Int)<5 by decide)
  refine ⟨s,k,hs0,hs1,hk0,hk1,?_,rfl⟩
  let m := - (-(t/D)/5)
  have hK : k= -(t/D)+5*m := by
    have hh := Int.emod_add_mul_ediv (-(t/D)) 5
    dsimp [k,m]
    omega
  have hT : t=s+D*(t/D) := (Int.emod_add_mul_ediv t D).symm
  refine ⟨m,?_⟩
  change t+D*k=s+10*n*m
  rw [hK]
  have hh : D=2*n := rfl
  grind


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem circleZ_period_multiple (P : Int → R × R) (M a k : Int)
    (hM : P (M+M)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) :
    circleZ P (a+2*M*k)=circleZ P a := by
  have h (b : Int) (j : Nat) : circleZ P (b+2*M*(j:Int))=circleZ P b := by
    induction j with
    | zero =>
      have he : b+2*M*(0:Nat)=b := by grind
      rw [he]
    | succ j ih =>
      have he : b+2*M*((j+1:Nat):Int)=b+2*M*(j:Int)+2*M := by
        rw [Int.natCast_add_one]; grind
      rw [he,full_turn_circleZ P M _ hM ha,ih]
  by_cases hk : 0≤k
  · have he : (k.toNat:Int)=k := by omega
    simpa only [he] using h a k.toNat
  · have he : ((-k).toNat:Int)= -k := by omega
    have h' := h (a+2*M*k) (-k).toNat
    rw [he,show a+2*M*k+2*M*(-k)=a by grind] at h'
    exact h'.symm

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem circleZ_reduce (P : Int → R × R) (M a : Int)
    (hM : P (M+M)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) :
    circleZ P a=circleZ P (a%(2*M)) := by
  conv => lhs; rw [← Int.emod_add_mul_ediv a (2*M),circleZ_period_multiple P M _ _ hM ha]

theorem circleZ_nontrivial (P : Int → R × R) (M j : Int)
    (hM : P (M+M)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hs : ∀ j, 0<j → j<M+M → 0<(P j).2)
    (hj : 0<j) (hj' : j<2*M) :
    circleZ P j≠1 := by
  intro h
  have hr := congrArg ComplexPair.re h
  have hi := congrArg ComplexPair.im h
  change (P (j+j)).1=(1:R) at hr
  change (P (j+j)).2=(0:R) at hi
  by_cases hh : j+j<M+M
  · have he := hs (j+j) (by omega) hh
    grind
  · by_cases he : j+j=M+M
    · rw [he,hM] at hr
      change (-1:R)=1 at hr
      grind
    · have hp := hs (j+j-(M+M)) (by omega) (by omega)
      have hEq : j+j=(M+M)+(j+j-(M+M)) := by omega
      rw [hEq,ha,hM] at hi
      change (-1:R)*(P (j+j-(M+M))).2+0*(P (j+j-(M+M))).1=0 at hi
      grind

theorem circleZ_eq_iff_div (P : Int → R × R) (M i j : Int) (hpos : 0<M)
    (h0 : P 0=(1,0)) (hM : P (M+M)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<M+M → 0<(P j).2) :
    circleZ P i=circleZ P j ↔ (2*M)∣(i-j) := by
  have z0 : circleZ P 0=1 := by unfold circleZ; rw [show (0:Int)+0=0 by decide,h0]; rfl
  constructor
  · intro h
    have he : circleZ P (i-j)=1 := by
      have ht := circleZ_add P ha i (-j)
      rw [show i+ -j=i-j by omega,h,← circleZ_conj P h0 ha hu,mul_conj] at ht
      have hU : norm (circleZ P j)=1 := hu (j+j)
      rw [hU] at ht
      exact ht
    let r := (i-j)%(2*M)
    have hr0 : 0≤r := Int.emod_nonneg _ (by omega)
    have hr1 : r<2*M := Int.emod_lt_of_pos _ (by omega)
    have hr : r=0 := by
      by_cases hn : 0<r
      · have hnt := circleZ_nontrivial P M r hM ha hs hn hr1
        have e : circleZ P r=1 := (circleZ_reduce P M (i-j) hM ha).symm.trans he
        exact False.elim (hnt e)
      · omega
    refine ⟨(i-j)/(2*M),?_⟩
    have hx := Int.emod_add_mul_ediv (i-j) (2*M)
    change r+2*M*((i-j)/(2*M))=i-j at hx
    rw [hr] at hx
    omega
  · rintro ⟨k,hk⟩
    have eq : i=j+2*M*k := by omega
    rw [eq,circleZ_period_multiple P M j k hM ha]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem onSegment_rotate (u a b x : ComplexPair R) (h : onSegment a b x) :
    onSegment (u*a) (u*b) (u*x) := by
  obtain ⟨t,ht,ht',rfl⟩ := h
  exact ⟨t,ht,ht',(affine_rotate _ _ _ _).symm⟩


theorem int_step_const {A : Type} (f : Int → A)
    (hs : ∀ i, f (i+1)=f i) (j : Int) : f j=f 0 := by
  have h (i : Int) (k : Nat) : f (i+(k:Int))=f i := by
    induction k with
    | zero => rw [show i+(0:Nat)=i by omega]
    | succ k ih =>
      rw [show i+((k+1:Nat):Int)=i+(k:Int)+1 by omega,hs,ih]
  by_cases hj : 0≤j
  · have he : (j.toNat:Int)=j := by omega
    simpa only [he,Int.zero_add] using h 0 j.toNat
  · have he : ((-j).toNat:Int)= -j := by omega
    have h' := h j (-j).toNat
    rw [he,show j+ -j=0 by omega] at h'
    exact h'.symm

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem normal_sequence (w : Phase5 R) (u : Int → ComplexPair R)
    (hs : ∀ j, u (j+1)=w.atIndex 1*u j) (j : Int) :
    u j=w.atIndex j*u 0 := by
  let E i := u i*w.atIndex (-i)
  have hE (i : Int) : E (i+1)=E i := by
    unfold E
    rw [hs]
    have h : w.atIndex 1*w.atIndex (-(i+1))=w.atIndex (-i) := by
      rw [← w.add,show 1+ -(i+1)= -i by omega]
    calc
      _ = u i*(w.atIndex 1*w.atIndex (-(i+1))) := by grind
      _ = _ := by rw [h]
  have hh := int_step_const E hE j
  have h1 : w.atIndex (-j)*w.atIndex j=1 := by
    rw [← w.add,show -j+j=0 by omega,w.zero]
  have h0 : E 0=u 0 := by
    unfold E
    rw [show -(0:Int)=0 by decide,w.zero,Semiring.mul_one]
  unfold E at hh
  change u j*w.atIndex (-j)=E 0 at hh
  rw [h0] at hh
  calc
    u j = (u j*w.atIndex (-j))*w.atIndex j := by
      rw [Semiring.mul_assoc,h1,Semiring.mul_one]
    _ = _ := by rw [hh,CommSemiring.mul_comm]

theorem anchored_chord_labels (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2)
    (c q : ComplexPair R) (hq : q≠0)
    (raw :
      let w := unitPhase5 P n hn h0 hN ha hu hs
      let v (j : Int) := c+w.atIndex j*q
      ∀ j : Int, ∃ i l : Int, 0≤i ∧ i<l ∧ l<5*n ∧
        onSegment (circleZ P (2*i)) (circleZ P (2*l)) (v (j-1)) ∧
        onSegment (circleZ P (2*i)) (circleZ P (2*l)) (v j)) :
    let w := unitPhase5 P n hn h0 hN ha hu hs
    let v (j : Int) := c+w.atIndex j*q
    ∃ s k : Int, ∃ e : Int → Int,
      0≤s ∧ s<2*n ∧ 0≤k ∧ k<5 ∧
      (∀ j, 0<e j ∧ e j<5*n ∧ e j%2=s%2) ∧
      (∀ j, e (j+5)=e j) ∧
      0<dot (w.atIndex k*q) (circleZ P s) ∧
      ∀ j : Int, onSegment (circleZ P (s+2*n*j-e j))
        (circleZ P (s+2*n*j+e j)) (v (k+j-1)) ∧
        onSegment (circleZ P (s+2*n*j-e j))
        (circleZ P (s+2*n*j+e j)) (v (k+j)) := by
  classical
  dsimp only at raw ⊢
  let w := unitPhase5 P n hn h0 hN ha hu hs
  let Z := circleZ P
  let v (j : Int) := c+w.atIndex j*q
  let r (j : Int) := w.atIndex (j-1)*q
  obtain ⟨nw,hw,_,_,_⟩ := unitPhase5_props P n hn h0 hN ha hu hs
  have hM : P (5*n+5*n)=(-1,0) := by rwa [show 5*n+5*n=10*n by omega]
  have hrn (j : Int) : r j≠0 := by
    intro he
    rcases no_zero_divisors _ _ he with h|h
    · have he' := nw (j-1)
      rw [h] at he'
      change (0:R)*0+0*0=1 at he'
      grind
    · exact hq h
  have rat (j : Int) : r j*w.atIndex 1=w.atIndex j*q := by
    have hh : w.atIndex j=w.atIndex (j-1)*w.atIndex 1 := by
      rw [← w.add,show j-1+1=j by omega]
    unfold r
    rw [hh]
    grind
  have rat' (j : Int) : r (j+1)=r j*w.atIndex 1 := by
    unfold r
    rw [show j+1-1=j by omega]
    exact (rat j).symm
  have local_exists (j : Int) : ∃ t e, OrientedChord P (5*n) c (r j) (w.atIndex 1) t e := by
    obtain ⟨i,l,hi,hil,hl,hL,hR⟩ := raw j
    apply orient_raw_chord P (5*n) i l h0 hM ha hu hi hil hl c (r j) (w.atIndex 1) (hrn j) hw
      hL
    rw [rat j]
    exact hR
  let t (j : Int) := Classical.choose (local_exists j)
  let f (j : Int) := Classical.choose (Classical.choose_spec (local_exists j))
  have lab (j : Int) : OrientedChord P (5*n) c (r j) (w.atIndex 1) (t j) (f j) :=
    Classical.choose_spec (Classical.choose_spec (local_exists j))
  let u (j : Int) := Z (t j)
  have un (j : Int) : norm (u j)=1 := hu (t j+t j)
  have up (j : Int) : 0<dot (r j) (u j) := (lab j).2.2.1
  have projs (j : Int) : dot (v (j-1)) (u j)=(Z (f j)).re ∧
      dot (v j) (u j)=(Z (f j)).re := by
    have hh := chord_dot_values P h0 ha hu (t j) (f j)
    have he0 := segment_preserves_line _ _ _ _ _ hh.1 hh.2 (lab j).2.2.2.1
    have he1 := segment_preserves_line _ _ _ _ _ hh.1 hh.2 (lab j).2.2.2.2
    rw [rat j] at he1
    exact ⟨he0,he1⟩
  have eql (j : Int) : dot (r j) (u j)=dot (r j*w.atIndex 1) (u j) := by
    have hp := projs j
    change dot (c+r j) (u j)=_ ∧ dot (c+w.atIndex j*q) (u j)=_ at hp
    rw [← rat j,dot_add,dot_add] at hp
    grind
  have step (j : Int) : u (j+1)=w.atIndex 1*u j := by
    have hh := eql (j+1)
    rw [rat' j] at hh
    have hp := up (j+1)
    rw [rat' j] at hp
    exact normals_rotate_consistently (r j) (w.atIndex 1) (u j) (u (j+1))
      (hrn j) (nw 1) hw (un j) (un (j+1)) (eql j) hh (up j) hp
  have wz (j : Int) : w.atIndex j=Z (2*n*j) := by
    change ofPair (P (4*n*j))=ofPair (P (2*n*j+2*n*j))
    rw [show 4*n*j=2*n*j+2*n*j by grind]
  obtain ⟨s,k,hs0,hs1,hk0,hk1,⟨m,hm⟩,_⟩ := anchor_shift (t 0) n hn
  have normal (j : Int) : u (k+j)=Z (s+2*n*j) := by
    rw [normal_sequence w u step,wz]
    change Z (2*n*(k+j))*Z (t 0)=_
    rw [← circleZ_add P ha]
    have E : 2*n*(k+j)+t 0=(s+2*n*j)+2*(5*n)*m := by
      have hE : 2*n*(k+j)+t 0=t 0+2*n*k+2*n*j := by grind
      rw [hE,hm]; grind
    rw [E,circleZ_period_multiple P (5*n) _ _ hM ha]
  let e (j : Int) := f (k+j)
  have e_range (j : Int) : 0<e j ∧ e j<5*n := (lab (k+j)).1
  have epar (j : Int) : e j%2=s%2 := by
    have hk : Z (t (k+j))=Z (s+2*n*j) := normal j
    have h := (circleZ_eq_iff_div P (5*n) _ _ (by omega) h0 hM ha hu
      (fun j hj hj' => hs j hj (by omega))).mp hk
    obtain ⟨m',hm'⟩ := h
    have H : (t (k+j))%2=s%2 := by
      have E : t (k+j) - (s+2*n*j)=2*(5*n)*m' := hm'
      have E' : t (k+j)=s+2*(n*j+5*n*m') := by
        have eq : 2*n*j+2*(5*n)*m'=2*(n*j+5*n*m') := by grind
        omega
      omega
    exact (lab (k+j)).2.1.symm.trans H
  have eper (j : Int) : e (j+5)=e j := by
    have h1 := (projs (k+(j+5))).2
    have h2 := (projs (k+j)).2
    have vp : v (k+(j+5))=v (k+j) := by
      unfold v
      rw [show k+(j+5)=k+j+5 by omega,phase5_add_period]
    have uper : u (k+(j+5))=u (k+j) := by
      rw [normal j,normal (j+5)]
      have E : s+2*n*(j+5)=(s+2*n*j)+2*(5*n) := by grind
      rw [E]
      exact full_turn_circleZ P (5*n) _ hM ha
    rw [vp,uper] at h1
    have eq : (Z (e (j+5))).re=(Z (e j)).re := h1.symm.trans h2
    exact chord_offset_unique P (10*n) _ _ h0 hN ha hu hs
      (e_range (j+5)).1 (e_range j).1 (by have := (e_range (j+5)).2; omega)
      (by have := (e_range j).2; omega) eq
  refine ⟨s,k,e,hs0,hs1,hk0,hk1,fun j => ⟨(e_range j).1,(e_range j).2,epar j⟩,
    eper,?_,?_⟩
  · have hp := up k
    have hu' : u k=Z s := by
      have h := normal 0
      simpa only [Int.add_zero,Int.mul_zero] using h
    rw [eql k,rat k,hu'] at hp
    exact hp
  · intro j
    have hL : Z (t (k+j)-e j)=Z (s+2*n*j-e j) := by
      change Z (t (k+j)+ -(e j))=Z ((s+2*n*j)+ -(e j))
      unfold Z
      rw [circleZ_add P ha,circleZ_add P ha]
      have hh : circleZ P (t (k+j))=circleZ P (s+2*n*j) := normal j
      rw [hh]
    have hR : Z (t (k+j)+e j)=Z (s+2*n*j+e j) := by
      unfold Z
      rw [circleZ_add P ha,circleZ_add P ha]
      have hh : circleZ P (t (k+j))=circleZ P (s+2*n*j) := normal j
      rw [hh]
    have h1 := (lab (k+j)).2.2.2.1
    have h2 := (lab (k+j)).2.2.2.2
    rw [rat (k+j)] at h2
    unfold Z at hL hR
    rw [← hL,← hR]
    exact ⟨h1,h2⟩


def RawInscribed (P : Int → R × R) (n : Int) (w : Phase5 R)
    (c q : ComplexPair R) : Prop :=
  q≠0 ∧ ∀ j : Int, ∃ i l : Int, 0≤i ∧ i<l ∧ l<5*n ∧
    onSegment (circleZ P (2*i)) (circleZ P (2*l)) (c+w.atIndex (j-1)*q) ∧
    onSegment (circleZ P (2*i)) (circleZ P (2*l)) (c+w.atIndex j*q)

def OffsetData (P : Int → R × R) (n : Int) (w : Phase5 R)
    (s : Int) (e : Int → Int) : Prop :=
  0≤s ∧ s<2*n ∧ (∀ j, 0<e j ∧ e j<5*n ∧ e j%2=s%2) ∧
  (∀ j, e (j+5)=e j) ∧
  0<sum5 (fun j => (circleZ P (e j)).re) ∧
  mode w (fun j => (circleZ P (e j)).re) 2=0 ∧
  ∀ j, e j-e (j+1)≤2*n ∧ e (j+1)-e j≤2*n ∧
    2*n≤e j+e (j+1) ∧ e j+e (j+1)≤8*n

def Anchored (P : Int → R × R) (n : Int) (w : Phase5 R) (c q : ComplexPair R)
    (s k : Int) (e : Int → Int) : Prop :=
  0≤s ∧ s<2*n ∧ 0≤k ∧ k<5 ∧ (∀ j, 0<e j ∧ e j<5*n) ∧
  0<dot (w.atIndex k*q) (circleZ P s) ∧
  ∀ j : Int, onSegment (circleZ P (s+2*n*j-e j)) (circleZ P (s+2*n*j+e j))
      (c+w.atIndex (k+j-1)*q) ∧
    onSegment (circleZ P (s+2*n*j-e j)) (circleZ P (s+2*n*j+e j))
      (c+w.atIndex (k+j)*q)

theorem raw_inscribed_offsets (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2)
    (c q : ComplexPair R)
    (raw : RawInscribed P n (unitPhase5 P n hn h0 hN ha hu hs) c q) :
    ∃ s k : Int, ∃ e : Int → Int,
      OffsetData P n (unitPhase5 P n hn h0 hN ha hu hs) s e ∧
      Anchored P n (unitPhase5 P n hn h0 hN ha hu hs) c q s k e := by
  let w := unitPhase5 P n hn h0 hN ha hu hs
  obtain ⟨s,k,e,hs0,hs1,hk0,hk1,he,hep,hpos,hj⟩ :=
    anchored_chord_labels P n hn h0 hN ha hu hs c q raw.1 raw.2
  let z := circleZ P
  let b := z (-s)
  let q' := b*(w.atIndex k*q)
  let c' := b*c
  have hp : 0<q'.re := by
    change 0<(z (-s)*(w.atIndex k*q)).re
    unfold dot at hpos
    rw [circleZ_conj P h0 ha hu,CommSemiring.mul_comm] at hpos
    exact hpos
  have em (a : Int) : b*z (s+a)=z a := by
    change circleZ P (-s)*circleZ P (s+a)=circleZ P a
    rw [← circleZ_add P ha,show -s+(s+a)=a by omega]
  have ev (j : Int) : b*(c+w.atIndex (k+j)*q)=c'+w.atIndex j*q' := by
    unfold c' q'
    rw [w.add]
    grind
  have hseg (j : Int) : onSegment (z (2*n*j-e j)) (z (2*n*j+e j))
      (c'+w.atIndex (j-1)*q') ∧
      onSegment (z (2*n*j-e j)) (z (2*n*j+e j)) (c'+w.atIndex j*q') := by
    have hL : b*z (s+2*n*j-e j)=z (2*n*j-e j) := by
      rw [show s+2*n*j-e j=s+(2*n*j-e j) by omega,em]
    have hR : b*z (s+2*n*j+e j)=z (2*n*j+e j) := by
      rw [show s+2*n*j+e j=s+(2*n*j+e j) by omega,em]
    have a := onSegment_rotate b _ _ _ (hj j).1
    have d := onSegment_rotate b _ _ _ (hj j).2
    change onSegment (b*z (s+2*n*j-e j)) (b*z (s+2*n*j+e j))
      (b*(c+w.atIndex (k+j-1)*q)) at a
    change onSegment (b*z (s+2*n*j-e j)) (b*z (s+2*n*j+e j))
      (b*(c+w.atIndex (k+j)*q)) at d
    rw [hL,hR,show k+j-1=k+(j-1) by omega,ev] at a
    rw [hL,hR,ev] at d
    exact ⟨a,d⟩
  have hd := geometry_recovers_offsets P n hn h0 hN ha hu hs e
    (fun j => ⟨(he j).1,(he j).2.1⟩) c' q' hp hseg
  exact ⟨s,k,e,⟨hs0,hs1,he,hep,hd⟩,
    ⟨hs0,hs1,hk0,hk1,fun j => ⟨(he j).1,(he j).2.1⟩,hpos,hj⟩⟩


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem affine_zero (a b : ComplexPair R) : affine 0 a b=a := by
  unfold affine
  have h : (1:R)-0=1 := by grind
  rw [h]
  change (1:ComplexPair R)*a+0*b=a
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem affine_one (a b : ComplexPair R) : affine 1 a b=b := by
  unfold affine
  have h : (1:R)-1=0 := by grind
  rw [h]
  change (0:ComplexPair R)*a+1*b=b
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem even_endpoints_are_outer (P : Int → R × R) (M s e : Int)
    (hM : P (M+M)=(-1,0)) (hpos : 0<M)
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (he : 0<e) (heM : e<M) (hpar : s%2=e%2) :
    ∃ i l : Int, 0≤i ∧ i<M ∧ 0≤l ∧ l<M ∧ i≠l ∧
      circleZ P (s-e)=circleZ P (2*i) ∧ circleZ P (s+e)=circleZ P (2*l) := by
  have reduce_even (x : Int) (hx : x%2=0) :
      ∃ i : Int, 0≤i ∧ i<M ∧ (x%(2*M))=2*i := by
    let r := x%(2*M)
    have r0 : 0≤r := Int.emod_nonneg _ (by omega)
    have r1 : r<2*M := Int.emod_lt_of_pos _ (by omega)
    have hc := Int.emod_add_mul_ediv x (2*M)
    change r+2*M*(x/(2*M))=x at hc
    have hp : r%2=0 := by
      have he' : 2*M*(x/(2*M))=2*(M*(x/(2*M))) := by grind
      rw [he'] at hc
      omega
    exact ⟨r/2,by omega,by omega,by omega⟩
  obtain ⟨i,hi,hi',hie⟩ := reduce_even (s-e) (by omega)
  obtain ⟨l,hl,hl',hle⟩ := reduce_even (s+e) (by omega)
  refine ⟨i,l,hi,hi',hl,hl',?_,?_,?_⟩
  · intro h
    have hh := Int.emod_add_mul_ediv (s+e) (2*M)
    have hh' := Int.emod_add_mul_ediv (s-e) (2*M)
    rw [hle,← h] at hh
    rw [hie] at hh'
    have eq : 2*e=2*M*((s+e)/(2*M)-(s-e)/(2*M)) := by
      have hEq : 2*M*((s+e)/(2*M)-(s-e)/(2*M))=
          2*M*((s+e)/(2*M))-2*M*((s-e)/(2*M)) := by grind
      omega
    have hd : (2*M)∣(2*e) := ⟨_,eq⟩
    have hR := Int.emod_eq_zero_of_dvd hd
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hR
    omega
  · rw [circleZ_reduce P M (s-e) hM ha,hie]
  · rw [circleZ_reduce P M (s+e) hM ha,hle]

theorem offsets_produce_raw (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2)
    (s : Int) (e : Int → Int)
    (data : OffsetData P n (unitPhase5 P n hn h0 hN ha hu hs) s e) :
    ∃ c q : ComplexPair R,
      RawInscribed P n (unitPhase5 P n hn h0 hN ha hu hs) c q ∧
      Anchored P n (unitPhase5 P n hn h0 hN ha hu hs) c q s 0 e := by
  let w := unitPhase5 P n hn h0 hN ha hu hs
  obtain ⟨s0,sN,he,hperiod,hmean,hmode,hfit⟩ := data
  obtain ⟨c,v,hpositive,hrot,_,hdistinct,hseg⟩ :=
    offsets_rebuild_geometry P n hn h0 hN ha hu hs e (fun j => ⟨(he j).1,(he j).2.1⟩)
      hperiod hfit hmean hmode
  let q := v 0-c
  let z := circleZ P
  let a := z s
  have hq : q≠0 := by
    intro h
    have h0' : v 0=c := by dsimp [q] at h; grind
    have hh := hrot 0
    change v 1-c=(v 0-c)*w.atIndex 1 at hh
    have h1 : v 1=c := by rw [h0'] at hh; grind
    exact (hdistinct 0 1 (by decide)) (h0'.trans h1.symm)
  have af (j : Int) : v j=c+w.atIndex j*q := by
    have hh := normal_sequence w (fun j => v j-c)
      (fun j => (hrot j).trans (CommSemiring.mul_comm _ _)) j
    change v j-c=w.atIndex j*q at hh
    grind
  have an : a≠0 := by
    intro h
    have ha' : norm a=1 := hu (s+s)
    rw [h] at ha'
    change (0:R)*0+0*0=1 at ha'
    grind
  have restored (j : Int) :
      onSegment (z (s+2*n*j-e j)) (z (s+2*n*j+e j)) (a*c+w.atIndex (j-1)*(a*q)) ∧
      onSegment (z (s+2*n*j-e j)) (z (s+2*n*j+e j)) (a*c+w.atIndex j*(a*q)) := by
    have h0' := hseg j 0 (by grind) (by grind)
    have h1' := hseg j 1 (by grind) (by grind)
    rw [affine_zero] at h0'
    rw [affine_one] at h1'
    have hL := onSegment_rotate a _ _ _ h0'
    have hR := onSegment_rotate a _ _ _ h1'
    have ae (b : Int) : a*z b=z (s+b) := (circleZ_add P ha s b).symm
    have av (j : Int) : a*v j=a*c+w.atIndex j*(a*q) := by rw [af]; grind
    change onSegment (a*z (2*n*j-e j)) (a*z (2*n*j+e j)) (a*v (j-1)) at hL
    change onSegment (a*z (2*n*j-e j)) (a*z (2*n*j+e j)) (a*v j) at hR
    rw [ae,ae,av,show s+(2*n*j-e j)=s+2*n*j-e j by omega,
      show s+(2*n*j+e j)=s+2*n*j+e j by omega] at hL
    rw [ae,ae,av,show s+(2*n*j-e j)=s+2*n*j-e j by omega,
      show s+(2*n*j+e j)=s+2*n*j+e j by omega] at hR
    exact ⟨hL,hR⟩
  refine ⟨a*c,a*q,⟨?_,?_⟩,?_⟩
  · intro h; exact (no_zero_divisors _ _ h).elim an hq
  · intro j
    obtain ⟨hL,hR⟩ := restored j
    have hm : P (5*n+5*n)=(-1,0) := by rwa [show 5*n+5*n=10*n by omega]
    have hpar : (s+2*n*j)%2=e j%2 := by
      have hh := (he j).2.2
      rw [show 2*n*j=2*(n*j) by grind]
      omega
    obtain ⟨i,l,i0,iM,l0,lM,ine,hZ1,hZ2⟩ :=
      even_endpoints_are_outer P (5*n) (s+2*n*j) (e j) hm (by omega) ha
        (he j).1 (he j).2.1 hpar
    unfold z at hL hR
    rw [hZ1,hZ2] at hL hR
    by_cases hil : i<l
    · exact ⟨i,l,i0,hil,lM,hL,hR⟩
    · exact ⟨l,i,l0,by omega,iM,onSegment_swap _ _ _ hL,onSegment_swap _ _ _ hR⟩
  · refine ⟨s0,sN,by omega,by omega,fun j => ⟨(he j).1,(he j).2.1⟩,?_,?_⟩
    · change 0<dot (w.atIndex 0*(a*q)) a
      rw [w.zero,Semiring.one_mul]
      have na : norm a=1 := hu (s+s)
      have h : dot (a*q) a=q.re := by
        have hh := dot_rotate a q 1 na
        rw [Semiring.mul_one] at hh
        rw [hh,dot_formula]
        change q.re*(1:R)+q.im*0=q.re
        grind
      rw [h]
      exact hpositive
    · intro j
      simpa only [Int.zero_add] using restored j

end A401089.UnlabelledChords
