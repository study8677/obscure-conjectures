import Std

namespace A401089.GenericOrbitCount

def parameter (a t : Nat) : Nat := a+t+t%2
def reverse (t : Nat) : Bool := t%2==1

def base (a u j : Nat) : Nat :=
  if j=0 then u else if j=1 then 4*a-u else if j=2 then 6*a-u else
    if j=3 then 5*a else 2*a+u

def index (phase : Nat) (rev : Bool) (k : Nat) : Nat :=
  if rev then (phase+5-k)%5 else (k+5-phase)%5

def whereIndex (phase : Nat) (rev : Bool) (j : Nat) : Nat :=
  if rev then (phase+5-j)%5 else (phase+j)%5

def tuple (a phase t : Nat) (k : Nat) : Nat :=
  base a (parameter a t) (index phase (reverse t) k)

theorem index_lt (phase : Nat) (rev : Bool) (k : Nat) : index phase rev k<5 := by
  cases rev <;> exact Nat.mod_lt _ (by decide)

theorem where_lt (phase : Nat) (rev : Bool) (j : Nat) : whereIndex phase rev j<5 := by
  cases rev <;> exact Nat.mod_lt _ (by decide)

theorem index_at_marker (phase : Nat) (rev : Bool) (j : Nat) (hp : phase<5) (hj : j<5) :
    index phase rev (whereIndex phase rev j)=j := by
  cases rev <;> simp [index,whereIndex] <;> omega

theorem index_zero (phase : Nat) (rev : Bool) (k : Nat) (hp : phase<5) (hk : k<5) :
    index phase rev k=0 ↔ k=phase := by
  cases rev <;> simp [index] <;> omega

theorem index_marker_unique (phase : Nat) (rev : Bool) (k j : Nat) (hp : phase<5) (hk : k<5) (hj : j<5)
    (h : index phase rev k=j) : k=whereIndex phase rev j := by
  cases rev <;> simp [index,whereIndex] at h ⊢ <;> omega

theorem parameter_bounds (a t : Nat) (ht : t<a) :
    a≤parameter a t ∧ parameter a t≤2*a ∧ (parameter a t)%2=a%2 := by
  unfold parameter
  omega

theorem base_lower (a u j : Nat) (_ha : a≤u) (hu : u≤2*a) (hj : j<5) :
    u≤base a u j := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [base] <;> omega

theorem base_min_unique (a u j : Nat) (ha : 0<a) (hl : a≤u) (hu : u<2*a) (hj : j<5)
    (h : base a u j=u) : j=0 := by
  have H : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl <;> simp [base] at * <;> omega

theorem base_max_unique (a u j : Nat) (ha : 0<a) (hl : a<u) (hu : u≤2*a) (hj : j<5)
    (h : base a u j=5*a) : j=3 := by
  have H : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl <;> simp [base] at * <;> omega

theorem parameter_inj_same_direction (a t t' : Nat)
    (hu : parameter a t=parameter a t') (hR : reverse t=reverse t') :
    t=t' := by
  have he (t : Nat) : reverse t=true ↔ t%2=1 := by simp [reverse]
  have h : t%2=t'%2 := by
    by_cases h1 : t%2=1
    · have h2 := (he t').mp (hR ▸ (he t).mpr h1)
      omega
    · have h2 : t'%2≠1 := fun H => h1 ((he t).mp (hR.symm ▸ (he t').mpr H))
      omega
  unfold parameter at hu
  omega

theorem parameter_endpoints_unique (a t t' : Nat) (ht : t<a) (ht' : t'<a)
    (he : parameter a t=parameter a t')
    (hend : parameter a t=a ∨ parameter a t=2*a) : t=t' := by
  unfold parameter at *
  omega

theorem tuple_at_marker (a phase t j : Nat) (hp : phase<5) (hj : j<5) :
    tuple a phase t (whereIndex phase (reverse t) j)=base a (parameter a t) j := by
  unfold tuple
  rw [index_at_marker phase _ j hp hj]

theorem tuple_injective (a p q t v : Nat) (hP : p<5) (hQ : q<5) (ht : t<a) (hv : v<a)
    (h : ∀ k,k<5 → tuple a p t k=tuple a q v k) :
    p=q ∧ t=v := by
  have ha : 0<a := by omega
  let A := parameter a t
  let B := parameter a v
  have hbA := parameter_bounds a t ht
  have hbB := parameter_bounds a v hv
  have hAB : A≤B := by
    let k := whereIndex q (reverse v) 0
    have ek : k<5 := where_lt q _ 0
    have h0 := h k ek
    have he : tuple a q v k=B := by rw [tuple_at_marker a q v 0 hQ (by decide)]; rfl
    rw [he] at h0
    have hB := base_lower a A (index p (reverse t) k) hbA.1 hbA.2.1 (index_lt p _ k)
    exact h0 ▸ hB
  have hBA : B≤A := by
    let k := whereIndex p (reverse t) 0
    have ek : k<5 := where_lt p _ 0
    have h0 := (h k ek).symm
    have he : tuple a p t k=A := by rw [tuple_at_marker a p t 0 hP (by decide)]; rfl
    rw [he] at h0
    have hA := base_lower a B (index q (reverse v) k) hbB.1 hbB.2.1 (index_lt q _ k)
    exact h0 ▸ hA
  have hEq : A=B := Nat.le_antisymm hAB hBA
  by_cases hend : A=2*a
  · have hTV : t=v := parameter_endpoints_unique a t v ht hv hEq (Or.inr hend)
    subst v
    let k := whereIndex p (reverse t) 3
    have hk : k<5 := where_lt p _ 3
    have hK : tuple a p t k=5*a := by rw [tuple_at_marker a p t 3 hP (by decide)]; rfl
    have hO : base a A (index q (reverse t) k)=5*a := (h k hk).symm.trans hK
    have hT := base_max_unique a A _ ha (by omega) (by omega) (index_lt q _ k) hO
    have hW := index_marker_unique q (reverse t) k 3 hQ hk (by decide) hT
    have hp : whereIndex p (reverse t) 3=whereIndex q (reverse t) 3 := hW
    have hComm : p=q := by
      cases hRev : reverse t <;> simp [hRev,whereIndex] at hp <;> omega
    exact ⟨hComm,rfl⟩
  · have hLt : A<2*a := by omega
    have hK : tuple a p t p=A := by
      unfold tuple
      rw [(index_zero p (reverse t) p hP hP).mpr rfl]
      rfl
    have hO : base a A (index q (reverse v) p)=A := by
      have hh := (h p hP).symm.trans hK
      change base a B _=A at hh
      rwa [← hEq] at hh
    have hZ := base_min_unique a A _ ha hbA.1 hLt (index_lt q _ p) hO
    have pq := (index_zero q (reverse v) p hQ hP).mp hZ
    subst q
    refine ⟨rfl,?_⟩
    by_cases hStart : A=a
    · exact parameter_endpoints_unique a t v ht hv hEq (Or.inl hStart)
    · have hA : a<A := by omega
      let k := whereIndex p (reverse t) 3
      have hk : k<5 := where_lt p _ 3
      have he : tuple a p t k=5*a := by rw [tuple_at_marker a p t 3 hP (by decide)]; rfl
      have hOther : base a A (index p (reverse v) k)=5*a := by
        have hh := (h k hk).symm.trans he
        change base a B _=5*a at hh
        rwa [← hEq] at hh
      have hI := base_max_unique a A _ ha hA hbA.2.1 (index_lt p _ k) hOther
      have hW := index_marker_unique p (reverse v) k 3 hP hk (by decide) hI
      have hP': whereIndex p (reverse t) 3=whereIndex p (reverse v) 3 := hW
      have hR : reverse t=reverse v := by
        cases h1 : reverse t <;> cases h2 : reverse v <;>
          simp [h1,h2,whereIndex] at * <;> omega
      exact parameter_inj_same_direction a t v hEq hR


theorem base_reverse_start (a j : Nat) (hj : j<5) :
    base a a ((5-j)%5)=base a a j := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [base] <;> omega

theorem base_reverse_end (a j : Nat) (hj : j<5) :
    base a (2*a) ((6-j)%5)=base a (2*a) j := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [base] <;> omega

theorem tuple_exhaustive (a u phase : Nat) (rev : Bool) (ha : 0<a)
    (hLo : a≤u) (hUp : u≤2*a) (hPar : u%2=a%2) (hPhase : phase<5) :
    ∃ p t, p<5 ∧ t<a ∧ ∀ k,k<5 → tuple a p t k=base a u (index phase rev k) := by
  by_cases h0 : u=a
  · refine ⟨phase,0,hPhase,ha,?_⟩
    intro k hk
    subst u
    have hR : reverse 0=false := by decide
    unfold tuple
    rw [hR,show parameter a 0=a by simp [parameter]]
    cases rev
    · rfl
    · have e : index phase true k=(5-index phase false k)%5 := by simp [index]; omega
      rw [e,base_reverse_start _ _ (index_lt _ _ _)]
  · by_cases h1 : u=2*a
    · subst u
      have hEven : a%2=0 := by omega
      have hParam : parameter a (a-1)=2*a := by unfold parameter; omega
      have hR : reverse (a-1)=true := by simp [reverse]; omega
      cases rev
      · refine ⟨(phase+1)%5,a-1,Nat.mod_lt _ (by decide),by omega,?_⟩
        intro k hk
        unfold tuple
        rw [hParam,hR]
        have e : index ((phase+1)%5) true k=(6-index phase false k)%5 := by simp [index]; omega
        rw [e,base_reverse_end _ _ (index_lt _ _ _)]
      · refine ⟨phase,a-1,hPhase,by omega,?_⟩
        intro k _hk
        unfold tuple
        rw [hParam,hR]
    · cases rev
      · refine ⟨phase,u-a,hPhase,by omega,?_⟩
        intro k _hk
        have H : (u-a)%2=0 := by omega
        have he : parameter a (u-a)=u := by unfold parameter; omega
        have hr : reverse (u-a)=false := by simp [reverse,H]
        simp only [tuple,he,hr]
      · refine ⟨phase,u-a-1,hPhase,by omega,?_⟩
        intro k _hk
        have H : (u-a-1)%2=1 := by omega
        have he : parameter a (u-a-1)=u := by unfold parameter; omega
        have hr : reverse (u-a-1)=true := by simp [reverse,H]
        simp only [tuple,he,hr]

def family (a : Nat) (f : Nat→Nat) : Prop :=
  ∃ u phase rev, a≤u ∧ u≤2*a ∧ u%2=a%2 ∧ phase<5 ∧
    ∀ k,k<5 → f k=base a u (index phase rev k)

theorem generic_orbit_cardinality (a : Nat) (ha : 0<a) :
    ∃ F : Fin (5*a) → (Fin 5→Nat),
      (∀ i j,F i=F j → i=j) ∧ ∀ f : Fin 5→Nat,
      (∃ g : Nat→Nat, family a g ∧ ∀ k : Fin 5, f k=g k.val) ↔ ∃ i,F i=f := by
  let F (i : Fin (5*a)) (j : Fin 5) := tuple a (i.val%5) (i.val/5) j.val
  refine ⟨F,?_,?_⟩
  · intro i j h
    have hI : i.val/5<a := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa [Nat.mul_comm] using i.isLt)
    have hJ : j.val/5<a := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa [Nat.mul_comm] using j.isLt)
    have eq := tuple_injective a (i.val%5) (j.val%5) (i.val/5) (j.val/5)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hI hJ
      (fun k hk => congrFun h ⟨k,hk⟩)
    apply Fin.ext
    have ei := Nat.mod_add_div i.val 5
    have ej := Nat.mod_add_div j.val 5
    rw [eq.1,eq.2,ej] at ei
    exact ei.symm
  · intro f
    constructor
    · rintro ⟨g,⟨u,p,b,hLo,hUp,hP,hB,hG⟩,hg⟩
      obtain ⟨p',t,hP',ht,hEq⟩ := tuple_exhaustive a u p b ha hLo hUp hP hB
      have H : p'+5*t<5*a := by omega
      let i : Fin (5*a) := ⟨p'+5*t,H⟩
      refine ⟨i,funext (fun k => ?_)⟩
      change tuple a ((p'+5*t)%5) ((p'+5*t)/5) k.val=f k
      have hM : (p'+5*t)%5=p' := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hP']
      have hD : (p'+5*t)/5=t := by
        rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hP',Nat.zero_add]
      rw [hM,hD,hEq k.val k.isLt,hg k,hG k.val k.isLt]
    · rintro ⟨i,rfl⟩
      let p := i.val%5
      let t := i.val/5
      have hl : t<a := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        simpa [Nat.mul_comm] using i.isLt)
      have hb := parameter_bounds _ _ hl
      exact ⟨tuple a p t,⟨parameter a t,p,reverse t,hb.1,hb.2.1,hb.2.2,
        Nat.mod_lt _ (by decide),fun _ _ => rfl⟩,fun _ => rfl⟩

end A401089.GenericOrbitCount
