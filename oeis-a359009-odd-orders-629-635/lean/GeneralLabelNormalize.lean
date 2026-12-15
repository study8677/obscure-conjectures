import GeneralShellIndex

namespace GeneralOddShell
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

structure ShortLabel (n : Nat) (p : Nat×Nat) where
  start : Nat
  stop : Nat
  len : Nat
  sb : start<n
  fb : stop<n
  lp : 0<len
  lb : len≤n/2
  step : (start+len)%n=stop
  names : (min start stop,max start stop)=p

theorem each_short_label {n a b : Nat} (ab : a<b) (bn : b<n) :
    Nonempty (ShortLabel n (a,b)) := by
  by_cases h : b-a≤n/2
  · have eq : a+(b-a)=b := by omega
    refine ⟨⟨a,b,b-a,by omega,bn,by omega,h,?_,?_⟩⟩
    · rw [eq,Nat.mod_eq_of_lt bn]
    · simp [Nat.min_eq_left (by omega : a≤b),Nat.max_eq_right (by omega : a≤b)]
  · have eq : b+(n-(b-a))=a+n := by omega
    refine ⟨⟨b,a,n-(b-a),bn,by omega,by omega,by omega,?_,?_⟩⟩
    · rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : a<n)]
    · simp [Nat.min_eq_right (by omega : a≤b),Nat.max_eq_left (by omega : a≤b)]

def symIx (n t : Nat) (f : Bool) (x : Nat) : Nat :=
  if f then (t+2*n-x)%n else (t+x)%n

def sortedPair (a b : Nat) : Nat×Nat := (min a b,max a b)

theorem sortedPair_comm (a b : Nat) : sortedPair a b=sortedPair b a := by
  simp only [sortedPair,Nat.min_comm,Nat.max_comm]

def labelMap (n t : Nat) (f : Bool) (p : Nat×Nat) : Nat×Nat :=
  sortedPair (symIx n t f p.1) (symIx n t f p.2)

theorem labelMap_sorted (n t : Nat) (f : Bool) (a b : Nat) :
    labelMap n t f (sortedPair a b)=sortedPair (symIx n t f a) (symIx n t f b) := by
  by_cases k : a≤b
  · simp [labelMap,sortedPair,Nat.min_eq_left k,Nat.max_eq_right k]
  · have q : b≤a := by omega
    simp only [labelMap,sortedPair,Nat.min_eq_right q,Nat.max_eq_left q]
    rw [Nat.min_comm (symIx n t f b),Nat.max_comm (symIx n t f b)]

theorem labelMap_short {n : Nat} {A : Nat×Nat} (t : Nat) (f : Bool) (M : ShortLabel n A) :
    labelMap n t f A=sortedPair (symIx n t f M.start) (symIx n t f M.stop) :=
  (congrArg (labelMap n t f) M.names.symm).trans (labelMap_sorted n t f M.start M.stop)

private theorem mods_small_gap {n a b : Nat}
    (h : a=b ∨ a=b+n ∨ a=b+2*n ∨ b=a+n ∨ b=a+2*n) :
    a%n=b%n := by
  have tw (x : Nat) : (x+2*n)%n=x%n := by
    rw [Nat.two_mul,←Nat.add_assoc,Nat.add_mod_right,Nat.add_mod_right]
  rcases h with h|h|h|h|h
  · rw [h]
  · rw [h,Nat.add_mod_right]
  · rw [h,tw]
  · rw [h,Nat.add_mod_right]
  · rw [h,tw]

theorem normalized_rotation {n s d b e sa ba : Nat}
    (sn : s<n) (dn : d<n) (bn : b<n) (en : e<n)
    (saEq : (s+d)%n=sa) (baEq : (b+e)%n=ba) :
    let t := n-s
    let k := shift n s b
    symIx n t false s=0 ∧ symIx n t false sa=d ∧
    symIx n t false b=k ∧ symIx n t false ba=(k+e)%n := by
  dsimp only [symIx,Bool.false_eq_true,ite_false]
  let t := n-s
  let k := shift n s b
  have te : t+s=n := by dsimp [t];omega
  have K : b+n-s=k ∨ b+n-s=k+n :=
    mod_lt_double_cases _ _ (by omega)
  have A : s+d=sa ∨ s+d=sa+n := by
    have hh := mod_lt_double_cases (s+d) n (by omega)
    rwa [saEq] at hh
  have B : b+e=ba ∨ b+e=ba+n := by
    have hh := mod_lt_double_cases (b+e) n (by omega)
    rwa [baEq] at hh
  change (t+s)%n=0 ∧ (t+sa)%n=d ∧ (t+b)%n=k ∧ (t+ba)%n=(k+e)%n
  refine ⟨by rw [te,Nat.mod_self],?_,?_,?_⟩
  · have z : t+sa=d ∨ t+sa=d+n := by omega
    have h := mods_small_gap (n:=n) (a:=t+sa) (b:=d) (by omega)
    rwa [Nat.mod_eq_of_lt dn] at h
  · have E : t+b=b+n-s := by dsimp [t];omega
    rw [E]
    rfl
  · exact mods_small_gap (by dsimp [t] at *;omega)

theorem normalized_reflection {n s d b e sa ba : Nat}
    (sn : s<n) (dn : d<n) (bn : b<n) (en : e<n)
    (saEq : (s+d)%n=sa) (baEq : (b+e)%n=ba) :
    let t := s+d
    let k := shift n s b
    let r := refl n d e k
    symIx n t true s=d ∧ symIx n t true sa=0 ∧
    symIx n t true ba=r ∧ symIx n t true b=(r+e)%n := by
  let t := s+d
  let k := shift n s b
  let j := (k+e)%n
  let R := d+2*n-j
  have kn : k<n := Nat.mod_lt _ (by omega)
  have jn : j<n := Nat.mod_lt _ (by omega)
  have K : b+n-s=k ∨ b+n-s=k+n :=
    mod_lt_double_cases _ _ (by omega)
  have J : k+e=j ∨ k+e=j+n :=
    mod_lt_double_cases _ _ (by omega)
  have A : s+d=sa ∨ s+d=sa+n := by
    have hh := mod_lt_double_cases (s+d) n (by omega)
    rwa [saEq] at hh
  have B : b+e=ba ∨ b+e=ba+n := by
    have hh := mod_lt_double_cases (b+e) n (by omega)
    rwa [baEq] at hh
  have rp : R+j=d+2*n := by dsimp [R];omega
  change (t+2*n-s)%n=d ∧ (t+2*n-sa)%n=0 ∧
    (t+2*n-ba)%n=R%n ∧ (t+2*n-b)%n=(R%n+e)%n
  refine ⟨?_,?_,?_,?_⟩
  · have E : t+2*n-s=d+2*n := by dsimp [t];omega
    have P := mods_small_gap (n:=n) (by exact Or.inr (Or.inr (Or.inl E)))
    rwa [Nat.mod_eq_of_lt dn] at P
  · have E : t+2*n-sa=2*n ∨ t+2*n-sa=3*n := by dsimp [t];omega
    rcases E with h|h <;> rw [h,Nat.mul_comm] <;> simp
  · exact mods_small_gap (by dsimp [t] at *;omega)
  · rw [Nat.mod_add_mod]
    exact mods_small_gap (by dsimp [t] at *;omega)

def normalizedOther (n d e i : Nat) : Nat×Nat :=
  let r := unphase n d e ((d+e)%2+2*i)
  sortedPair r ((r+e)%n)

theorem normalize_short_labels {n : Nat} {A B : Nat×Nat}
    (a : ShortLabel n A) (b : ShortLabel n B) :
    ∃ (i t : Nat) (f : Bool), i<(n-(a.len+b.len)%2)/2+1 ∧
      labelMap n t f A=(0,a.len) ∧ labelMap n t f B=normalizedOther n a.len b.len i := by
  let k := shift n a.start b.start
  have nP := a.sb
  have al := a.lb
  have bl := b.lb
  have aN : a.len<n := by omega
  have bN : b.len<n := by omega
  have kN : k<n := Nat.mod_lt _ (by omega)
  obtain ⟨i,ih,h⟩ := canonical_slot (d:=a.len) (e:=b.len) (k:=k) (by omega) (by omega) kN
  rcases h with h|h
  · let t := n-a.start
    obtain ⟨a0,a1,b0,b1⟩ := normalized_rotation a.sb aN b.sb bN a.step b.step
    change symIx n t false a.start=0 at a0
    change symIx n t false a.stop=a.len at a1
    change symIx n t false b.start=k at b0
    change symIx n t false b.stop=(k+b.len)%n at b1
    refine ⟨i,t,false,ih,?_,?_⟩
    · rw [labelMap_short t false a,a0,a1]
      simp [sortedPair]
    · rw [labelMap_short t false b,b0,b1]
      simp only [normalizedOther,h]
  · let t := a.start+a.len
    let r := refl n a.len b.len k
    obtain ⟨a1,a0,b0,b1⟩ := normalized_reflection a.sb aN b.sb bN a.step b.step
    change symIx n t true a.start=a.len at a1
    change symIx n t true a.stop=0 at a0
    change symIx n t true b.stop=r at b0
    change symIx n t true b.start=(r+b.len)%n at b1
    refine ⟨i,t,true,ih,?_,?_⟩
    · rw [labelMap_short t true a,a0,a1]
      simp [sortedPair]
    · rw [labelMap_short t true b,b0,b1,sortedPair_comm]
      simp only [normalizedOther,h,r]

theorem canonical_unordered_pair_of_labels {n a b c d : Nat}
    (ab : a<b) (bn : b<n) (cd : c<d) (dn : d<n) :
    ∃ (l m i t : Nat) (f : Bool),
      0<l ∧ l≤m ∧ m≤n/2 ∧ i<(n-(l+m)%2)/2+1 ∧
      ((labelMap n t f (a,b)=(0,l) ∧ labelMap n t f (c,d)=normalizedOther n l m i) ∨
       (labelMap n t f (c,d)=(0,l) ∧ labelMap n t f (a,b)=normalizedOther n l m i)) := by
  obtain ⟨x⟩ := each_short_label ab bn
  obtain ⟨y⟩ := each_short_label cd dn
  by_cases h : x.len≤y.len
  · obtain ⟨i,t,f,a,b,c⟩ := normalize_short_labels x y
    exact ⟨x.len,y.len,i,t,f,x.lp,h,y.lb,a,Or.inl ⟨b,c⟩⟩
  · obtain ⟨i,t,f,a,b,c⟩ := normalize_short_labels y x
    exact ⟨y.len,x.len,i,t,f,y.lp,by omega,x.lb,a,Or.inr ⟨b,c⟩⟩

#print axioms canonical_unordered_pair_of_labels
end GeneralOddShell
