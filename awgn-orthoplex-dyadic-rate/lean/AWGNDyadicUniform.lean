import AWGNDyadicUpperBudget
import AWGNDyadicThresholds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem dyadic_uniform_achievability (k g : Nat) (k1 : 1≤k) (g1 : 1≤g) :
    ∃ S : R,0<S ∧ ∀ s : R,S≤s →
      ∃ m : Nat,256*g+16≤m ∧ dyadicScale m≤s ∧ s<dyadicScale (m+1) ∧
      ∃ X : Fin ((k+k)+g)→Fin (k+g)→R, (∀ i,dot (X i) (X i)=1) ∧
        orderedTangentEnergy realExp s X≤4*((k:R)*(k:R)-(k:R))+
        (512*(g:R)*(4*((k:R)*(k:R)-(k:R)))*(m:R)*(m:R)
         +2*(((k+k)+g:Nat):R)*(((k+k)+g:Nat):R))/s := by
  let N := 256*g+16
  let S := dyadicScale N
  have H := dyadic_scale_mono (show 0≤N by omega)
  change (1:R)≤S at H
  refine ⟨S,by grind,fun s hs=>?_⟩
  obtain ⟨m,L,U⟩ := dyadic_bracket s (by grind)
  have mN := dyadic_bracket_index_large hs U
  have eq : dyadicScale (m+1)=2*dyadicScale m := by
    unfold dyadicScale
    rw [Nat.pow_succ,natr_mul]
    change ((2^m:Nat):R)*2=2*((2^m:Nat):R)
    grind only
  rw [eq] at U
  have V := AwgnFieldToolkit.le_of_lt U
  obtain ⟨small,gsmall,active⟩ := dyadic_parameter_small mN s V
  have J : s<dyadicScale (m+1) := by rw [eq]; exact U
  exact ⟨m,mN,L,J,dyadic_explicit_upper k g m k1 g1 (by omega) s L V small gsmall active⟩

end AwgnCompletion
