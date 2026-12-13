import AWGNDyadicUniform
import AWGNPaperTransferInterface

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem paper_soft_minimum_dyadic_upper (k g : Nat) (k1 : 1≤k) (g1 : 1≤g)
    (V : R→R) (hV : IsPaperSoftMinimum k g 0 V) :
    ∃ Γ : R,0<Γ ∧ ∀ γ : R, Γ≤γ →
      let s : R := ((k+g:Nat):R)*γ/4
      ∃ m : Nat,256*g+16≤m ∧ dyadicScale m≤s ∧ s<dyadicScale (m+1) ∧
      V γ≤4*((k:R)*(k:R)-(k:R))+
        (512*(g:R)*(4*((k:R)*(k:R)-(k:R)))*(m:R)*(m:R)
         +2*(((k+k)+g:Nat):R)*(((k+k)+g:Nat):R))/s := by
  obtain ⟨S,hS,H⟩ := dyadic_uniform_achievability k g k1 g1
  let n : R := ((k+g:Nat):R)
  have npos : 0<n := by
    have P := nat_real_le (show 1≤k+g by omega)
    dsimp [n]
    grind
  let Γ := 4*S/n
  have E : Γ*n=4*S := AwgnFieldToolkit.div_mul_cancel (by grind)
  have Γ0 : 0<Γ := by
    have Q := AwgnFieldToolkit.mul_pos (show 0<4*S by grind) (inverse_positive_of_positive n npos)
    dsimp [Γ]; grind
  refine ⟨Γ,Γ0,fun γ hγ=>?_⟩
  intro s
  have γ0 : 0<γ := by grind
  have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hγ (show 0≤n by grind)
  rw [E] at L
  have sl : S≤s := by change S≤n*γ/4; grind
  obtain ⟨m,mN,l,u,X,hX,Xv⟩ := H s sl
  have B := (hV γ γ0).1 X hX
  rw [centered_paper_energy_is_ordered_energy] at B
  change V γ≤orderedTangentEnergy realExp s X at B
  exact ⟨m,mN,l,u,AwgnFieldToolkit.le_trans B Xv⟩

/-- The finite upper bound transfers to the normalized exact ML value
using the comparison already supplied by the original paper. -/
theorem paper_normalized_ml_dyadic_upper (k g : Nat) (k1 : 1≤k) (g1 : 1≤g)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum k g 0 V)
    (B C : R)
    (publishedBound : ∀ γ:R,B≤γ→
      realAbs (normalizedML γ-V γ)≤C/(((k+g:Nat):R)*γ)) :
    ∃ Γ : R,0<Γ ∧ ∀ γ : R, Γ≤γ →
      let s : R := ((k+g:Nat):R)*γ/4
      ∃ m : Nat,256*g+16≤m ∧ dyadicScale m≤s ∧ s<dyadicScale (m+1) ∧
      normalizedML γ≤4*((k:R)*(k:R)-(k:R))+
        (512*(g:R)*(4*((k:R)*(k:R)-(k:R)))*(m:R)*(m:R)
         +2*(((k+k)+g:Nat):R)*(((k+k)+g:Nat):R))/s
        + C/(((k+g:Nat):R)*γ) := by
  obtain ⟨P,p0,H⟩ := paper_soft_minimum_dyadic_upper k g k1 g1 V hV
  let Γ := P+realAbs B
  have abs := realAbs_bounds B
  have pΓ : 0<Γ := by dsimp [Γ]; grind
  refine ⟨Γ,pΓ,fun γ hγ=>?_⟩
  intro s
  have γP : P≤γ := by dsimp [Γ] at hγ; grind
  have γB : B≤γ := by dsimp [Γ] at hγ; grind
  obtain ⟨m,mN,L,U,E⟩ := H γ γP
  have A := publishedBound γ γB
  have Q := realAbs_bounds (normalizedML γ-V γ)
  refine ⟨m,mN,L,U,?_⟩
  dsimp only [s]
  grind only

end AwgnCompletion
