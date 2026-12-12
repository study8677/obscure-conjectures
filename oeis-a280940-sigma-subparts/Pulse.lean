import RawRows

namespace DivisorFold

/-- The signed OEIS A237048 column, in its official odd/even divisibility
form (valid when this column exists). -/
def pulse (n k : Nat) : Int :=
  if k%2=1 then
    if k∣n then 1 else 0
  else
    if k∣n-k/2 then -1 else 0

def leftPulse (n : Nat) : Nat → Int
  | 0 => 0
  | k+1 => leftPulse n k+pulse n (k+1)

theorem even_pulse_shape (n k : Nat) (K : 0<k) (E : k%2=0) (H : k/2≤n) :
    k∣n-k/2 ↔ k/2∣n ∧ ¬k∣n := by
  let d := k/2
  have eq : k=2*d := by unfold d; omega
  have d0 : 0<d := by omega
  change k∣n-d ↔ d∣n ∧ ¬k∣n
  constructor
  · rintro ⟨a,Na⟩
    have x : n=d*(2*a+1) := by
      rw [eq,show d*(2*a+1)=(2*d)*a+d by grind] at *
      unfold d at *
      omega
    exact ⟨⟨_,x⟩,by
      rw [eq,double_divisor_iff n d (2*a+1) d0 x.symm]
      omega⟩
  · rintro ⟨⟨a,Na⟩,no⟩
    have o : ¬2∣a := by
      rw [eq,double_divisor_iff n d a d0 Na.symm] at no
      exact no
    have e : a=2*(a/2)+1 := by omega
    refine ⟨a/2,?_⟩
    rw [eq]
    have F : n=2*d*(a/2)+d := by
      calc
        n=d*a := Na
        _=d*(2*(a/2)+1) := congrArg (d*·) e
        _=2*d*(a/2)+d := by grind
    omega

theorem width_step_is_pulse (n k : Nat) (hn : 0<n) (K : 0<k) (Kl : k≤cutoff n) :
    width (divisors n) k - width (divisors n) (k-1)=pulse n k := by
  have eq := divisor_width_delta n k _ hn K (divisors_nodup n) (fun d=>mem_divisors n d hn)
  have I := (triangular_spec n (cutoff n) k (cutoff_spec n hn)).mp Kl
  have kB : k≤2*n := by
    have X : k*1≤k*(k+1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at X
    omega
  by_cases O : k%2=1
  · have no : ¬(k%2=0 ∧ k/2∣n) := by omega
    simpa [pulse,O,no] using eq
  · have en : k%2=0 := by omega
    have F := even_pulse_shape n k K en (by omega)
    by_cases a : k∣n
    · have D : k/2∣n :=
        Nat.dvd_trans ⟨2,by omega⟩ a
      have h : ¬ k∣n-k/2 := fun x=>(F.mp x).2 a
      simpa [pulse,O,en,a,D,h] using eq
    · by_cases D : k/2∣n
      · have t := F.mpr ⟨D,a⟩
        simpa [pulse,O,en,a,D,t] using eq
      · have t : ¬k∣n-k/2 := fun x=>D (F.mp x).1
        simpa [pulse,O,en,a,D,t] using eq

theorem literal_left_width (n k : Nat) (hn : 0<n) (K : k≤cutoff n) :
    width (divisors n) k=leftPulse n k := by
  induction k with
  | zero =>
    have nonneg := width_nonneg (divisors n) 0
    have notpos : ¬0<width (divisors n) 0 := by
      intro P
      obtain ⟨d,dm,z,q⟩ := (width_positive _ _).mp P
      omega
    simp only [leftPulse]
    omega
  | succ k ih =>
    have e := width_step_is_pulse n (k+1) hn (by omega) K
    have H := ih (by omega)
    rw [show k+1-1=k by omega,H] at e
    simp only [leftPulse]
    omega

def literalWidth (n k : Nat) : Int :=
  let r := cutoff n
  if k≤r then leftPulse n k else leftPulse n (2*r+1-k)

theorem folded_literal (n k : Nat) (hn : 0<n) :
    folded (divisors n) (cutoff n) k=literalWidth n k := by
  unfold folded literalWidth
  by_cases L : k≤cutoff n
  · rw [ite_eq_left L,ite_eq_left L,literal_left_width n k hn L]
  · rw [ite_eq_right L,ite_eq_right L]
    exact literal_left_width n _ hn (by omega)

def literalGeomRow (n : Nat) : List Nat :=
  flaggedCounts 0 ((List.range (2*cutoff n+1)).map (fun k =>
    (decide (0<k ∧ literalWidth n (k-1)<literalWidth n k),
     decide (literalWidth n (k-1)=0))))

theorem literal_geometric_eq (n : Nat) (hn : 0<n) :
    rawGeomRow n=literalGeomRow n := by
  simp only [rawGeomRow,rawGeomRowAt,literalGeomRow,runFlag,folded_literal n _ hn]

/-- All rows, comparing the literal divisor-gap scan and the independent
periodic construction from the original OEIS geometric width triangle. -/
theorem oeis_rowwise (n : Nat) (hn : 0<n) : rawDivisorRow n=literalGeomRow n :=
  (A384225_eq_A280940 n hn).trans (literal_geometric_eq n hn)

end DivisorFold
