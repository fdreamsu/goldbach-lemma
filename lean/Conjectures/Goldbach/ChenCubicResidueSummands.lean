import Mathlib
import Conjectures.Cuts.Task200cb2ac309d434301f1b1c2

namespace Conjectures.Goldbach.ChenCubicResidueSummands

open scoped Classical

noncomputable section

def Chen (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2

def Compatible (n : ℕ) : Prop :=
  ∃ a b : ℕ, a < 91 ∧ b < 91 ∧ (a * (a + 2) * b * (b + 2)).Coprime 91 ∧
    Nat.mod (a + b) 91 = Nat.mod n 91 ∧
    (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod a 7) ∧
    (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod b 13)

def Represented (n : ℕ) : Prop :=
  ∃ p q : ℕ, Chen p ∧ Chen q ∧ p + q = n ∧
    (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod p 7) ∧
    (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod q 13)

def convolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, f t.1 * g t.2

private theorem convolution_comm (f g : ℕ → ℝ) (n : ℕ) :
    convolution f g n = convolution g f n := by
  simpa only [convolution, Prod.swap, mul_comm] using
    (Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun t => g t.1 * f t.2))

def Cube (d : ℕ) (r : ZMod d) : Prop := ∃ u : ℕ, ((u ^ 3 : ℕ) : ZMod d) = r

/-- Residues of one summand for which all four linear forms avoid the local prime. -/
def unitClasses (d : ℕ) [NeZero d] (r : ZMod d) : Finset (ZMod d) :=
  Finset.univ.filter fun x => x != 0 && x + 2 != 0 && r - x != 0 && r - x + 2 != 0

def cubicUnitClasses (d : ℕ) [NeZero d] (r : ZMod d) : Finset (ZMod d) :=
  (unitClasses d r).filter fun x => x ∈ Finset.univ.image (fun t : ZMod d => t ^ 3)

theorem mem_cubicUnitClasses {d : ℕ} [NeZero d] {r x : ZMod d} :
    x ∈ cubicUnitClasses d r ↔ x ∈ unitClasses d r ∧ Cube d x := by
  rw [cubicUnitClasses, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
    exact ⟨t.val, by simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using ht⟩
  · rintro ⟨t, ht⟩
    exact Finset.mem_image.mpr ⟨(t : ZMod d), Finset.mem_univ _, by simpa using ht⟩

/-- The two coordinates of a left summand are its class modulo seven and its
partner's class modulo thirteen. Together they determine its class modulo ninety-one. -/
def localCoordinates (n : ℕ) : ZMod 91 ≃ ZMod 7 × ZMod 13 :=
  (ZMod.chineseRemainder (show Nat.Coprime 7 13 by decide)).toEquiv.trans
    ((Equiv.refl (ZMod 7)).prodCongr (Equiv.subLeft (n : ZMod 13)))

def pairedResidues (n : ℕ) (A : Finset (ZMod 7)) (B : Finset (ZMod 13)) : Finset (ZMod 91) :=
  (A ×ˢ B).map (localCoordinates n).symm.toEmbedding

theorem mem_pairedResidues {n : ℕ} {A : Finset (ZMod 7)} {B : Finset (ZMod 13)} {x : ZMod 91} :
    x ∈ pairedResidues n A B ↔ (localCoordinates n x).1 ∈ A ∧ (localCoordinates n x).2 ∈ B := by
  simp only [pairedResidues, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_product]

def unitResidues (n : ℕ) := pairedResidues n (unitClasses 7 n) (unitClasses 13 n)
def cubicResidues (n : ℕ) := pairedResidues n (cubicUnitClasses 7 n) (cubicUnitClasses 13 n)

private theorem localCoordinates_sum (p q : ℕ) :
    localCoordinates (p + q) (p : ZMod 91) = ((p : ZMod 7), (q : ZMod 13)) := by
  simp [localCoordinates, Prod.map, Equiv.subLeft_apply]

private theorem mem_unitClasses_sum (d : ℕ) [Fact d.Prime] (p q : ℕ) :
    (p : ZMod d) ∈ unitClasses d (p + q) ↔ (p * (p + 2) * q * (q + 2)).Coprime d := by
  rw [← ZMod.isUnit_iff_coprime, isUnit_iff_ne_zero]
  simp [unitClasses, and_assoc]

theorem mem_unitResidues_sum (p q : ℕ) :
    (p : ZMod 91) ∈ unitResidues (p + q) ↔ (p * (p + 2) * q * (q + 2)).Coprime 91 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [unitResidues, mem_pairedResidues, localCoordinates_sum]
  simp only [Nat.cast_add]
  change (p : ZMod 7) ∈ unitClasses 7 (p + q) ∧ (q : ZMod 13) ∈ unitClasses 13 (p + q) ↔
    (p * (p + 2) * q * (q + 2)).Coprime (7 * 13)
  rw [mem_unitClasses_sum, add_comm (p : ZMod 13) q, mem_unitClasses_sum,
    Nat.coprime_mul_iff_right]
  rw [show q * (q + 2) * p * (p + 2) = p * (p + 2) * q * (q + 2) by ring]

theorem mem_cubicResidues_sum (p q : ℕ) :
    (p : ZMod 91) ∈ cubicResidues (p + q) ↔
    (p * (p + 2) * q * (q + 2)).Coprime 91 ∧
      (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod p 7) ∧
      (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod q 13) := by
  rw [← mem_unitResidues_sum, cubicResidues, unitResidues, mem_pairedResidues,
    mem_pairedResidues, localCoordinates_sum, mem_cubicUnitClasses, mem_cubicUnitClasses]
  simp only [Cube, ZMod.natCast_eq_natCast_iff']
  tauto

private theorem density_seven : ∀ r : ZMod 7, r ≠ 6 →
    1 ≤ (cubicUnitClasses 7 r).card ∧ (unitClasses 7 r).card ≤ 3 * (cubicUnitClasses 7 r).card := by
  decide

private theorem density_thirteen : ∀ r : ZMod 13,
    2 ≤ (cubicUnitClasses 13 r).card ∧
    2 * (unitClasses 13 r).card ≤ 9 * (cubicUnitClasses 13 r).card := by
  decide

theorem local_density (n : ℕ) (h6 : Nat.mod n 6 = 4) (hc : Compatible n) :
    2 ≤ (cubicResidues n).card ∧ 2 * (unitResidues n).card ≤ 27 * (cubicResidues n).card := by
  have hclass := (Conjectures.Cuts.Task200cb2ac309d434301f1b1c2 n).mp ⟨h6, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hclass
  have h7 : (n : ZMod 7) ≠ 6 := by
    intro he
    have := (ZMod.natCast_eq_natCast_iff' n 6 7).mp he
    omega
  obtain ⟨h7pos, h7ratio⟩ := density_seven n h7
  obtain ⟨h13pos, h13ratio⟩ := density_thirteen n
  simp only [cubicResidues, unitResidues, pairedResidues, Finset.card_map, Finset.card_product]
  refine ⟨Nat.mul_le_mul h7pos h13pos, ?_⟩
  calc
    _ = (unitClasses 7 n).card * (2 * (unitClasses 13 n).card) := by ring
    _ ≤ (3 * (cubicUnitClasses 7 n).card) * (9 * (cubicUnitClasses 13 n).card) :=
      Nat.mul_le_mul h7ratio h13ratio
    _ = _ := by ring

theorem local_density_sharp {n : ℕ} (hn : Nat.mod n 91 = 64) :
    (cubicResidues n).card = 2 ∧ (unitResidues n).card = 27 := by
  have h91 : Nat.ModEq 91 n 64 := hn
  have h7 : (n : ZMod 7) = 1 :=
    ((ZMod.natCast_eq_natCast_iff n 64 7).mpr (h91.of_dvd (by decide))).trans (by decide)
  have h13 : (n : ZMod 13) = 12 :=
    ((ZMod.natCast_eq_natCast_iff n 64 13).mpr (h91.of_dvd (by decide))).trans (by decide)
  simp only [cubicResidues, unitResidues, pairedResidues, Finset.card_map, Finset.card_product, h7, h13]
  decide

/-- One complete period after imposing any further conditions of period coprime to 91. -/
def sieveResidues {d : ℕ} (hd : Nat.Coprime 91 d) (A : Finset (ZMod 91))
    (S : Finset (ZMod d)) : Finset (ZMod (91 * d)) :=
  (A ×ˢ S).map (ZMod.chineseRemainder hd).symm.toEquiv.toEmbedding

theorem local_density_after_sieving {n d : ℕ} (hd : Nat.Coprime 91 d)
    (h6 : Nat.mod n 6 = 4) (hc : Compatible n) (S : Finset (ZMod d)) :
    2 * S.card ≤ (sieveResidues hd (cubicResidues n) S).card ∧
    2 * (sieveResidues hd (unitResidues n) S).card ≤
      27 * (sieveResidues hd (cubicResidues n) S).card := by
  obtain ⟨hpos, hratio⟩ := local_density n h6 hc
  simp only [sieveResidues, Finset.card_map, Finset.card_product, ← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ hpos, Nat.mul_le_mul_right _ hratio⟩


private theorem cube_iff (d n : ℕ) :
    Cube d n ↔ ∃ u : ℕ, Nat.mod (u ^ 3) d = Nat.mod n d :=
  exists_congr fun u => ZMod.natCast_eq_natCast_iff' (u ^ 3) n d

def restrictCubes (d : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Cube d k then f k else 0

private def reflected (d : ℕ) (r : ZMod d) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Cube d (r - k) then h k else 0

private theorem convolution_reflect (d n : ℕ) (f h : ℕ → ℝ) :
    convolution (restrictCubes d f) h n = convolution f (reflected d n h) n := by
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ hpq
  have hadd : (p : ZMod d) + q = n := by
    simpa only [Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod d))
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hpq : p + q = n)
  have heq : (n : ZMod d) - q = p := sub_eq_iff_eq_add.mpr hadd.symm
  by_cases hc : Cube d p <;> simp [restrictCubes, reflected, heq, hc]

def Majorized (h G : ℕ → ℝ) : Prop := ∀ k, 0 ≤ h k ∧ h k ≤ G k

private theorem restrict_majorized {h G : ℕ → ℝ} (hh : Majorized h G) (d : ℕ) :
    Majorized (restrictCubes d h) G := by
  intro k
  by_cases hc : Cube d k
  · simpa [restrictCubes, hc] using hh k
  · simpa [restrictCubes, hc] using (hh k).1.trans (hh k).2

/-- One-sided convolution comparison against all functions bounded by the sieve majorant. -/
def SieveComparison (D : Finset ℕ) (B : ℕ) (w m G err : ℕ → ℝ) : Prop :=
  ∀ h : ℕ → ℝ, Majorized h G → ∃ E : Finset ℕ, E.card ≤ B ∧
    ∀ n ∈ D, n ∉ E → convolution m h n ≤ convolution w h n + err n

/-- On each target residue class the restriction on the first summand is a fixed test
on the second. Taking the union of the exceptional sets costs one factor of the modulus. -/
theorem restrict_comparison {D : Finset ℕ} {B : ℕ} {w m G err : ℕ → ℝ}
    (hc : SieveComparison D B w m G err) (d : ℕ) [NeZero d] :
    SieveComparison D (d * B) (restrictCubes d w) (restrictCubes d m) G err := by
  intro h hh
  have htest (r : ZMod d) : Majorized (reflected d r h) G := by
    intro k
    by_cases hcube : Cube d (r - k)
    · simpa [reflected, hcube] using hh k
    · simpa [reflected, hcube] using (hh k).1.trans (hh k).2
  choose E hsize hbound using fun r : ZMod d => hc (reflected d r h) (htest r)
  refine ⟨Finset.univ.biUnion E, ?_, ?_⟩
  · simpa only [Finset.card_univ, ZMod.card] using
      Finset.card_biUnion_le_card_mul Finset.univ E B (fun r _ => hsize r)
  · intro n hn hout
    have he : n ∉ E (n : ZMod d) := fun hmem =>
      hout (Finset.mem_biUnion.mpr ⟨(n : ZMod d), Finset.mem_univ _, hmem⟩)
    simpa only [convolution_reflect] using hbound (n : ZMod d) n hn he

private theorem represented_of_positive {w : ℕ → ℝ} {n : ℕ}
    (hs : ∀ p, w p ≠ 0 → Chen p)
    (hp : 0 < convolution (restrictCubes 7 w) (restrictCubes 13 w) n) : Represented n := by
  by_contra hn
  have hz : convolution (restrictCubes 7 w) (restrictCubes 13 w) n = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨p, q⟩ hpq
    by_cases hl : Cube 7 p
    · by_cases hr : Cube 13 q
      · by_cases hwp : w p = 0
        · simp [restrictCubes, hwp]
        by_cases hwq : w q = 0
        · simp [restrictCubes, hwq]
        exact (hn ⟨p, q, hs p hwp, hs q hwq, Finset.HasAntidiagonal.mem_antidiagonal.mp hpq,
          (cube_iff 7 p).mp hl, (cube_iff 13 q).mp hr⟩).elim
      · simp [restrictCubes, hr]
    · simp [restrictCubes, hl]
  exact (ne_of_gt hp) hz

/-- Analytic inputs on one block. The model may itself fail on an exceptional set. -/
def BlockEstimate (D : Finset ℕ) (B : ℕ) : Prop :=
  ∃ (w m G err : ℕ → ℝ) (E : Finset ℕ),
    (∀ p, w p ≠ 0 → Chen p) ∧ Majorized w G ∧ Majorized m G ∧
    SieveComparison (D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n)) B w m G err ∧ E.card ≤ B ∧
    ∀ n ∈ D, Nat.mod n 6 = 4 → Compatible n → n ∉ E →
      2 * err n < convolution (restrictCubes 7 m) (restrictCubes 13 m) n

theorem exception_card_le {D : Finset ℕ} {B : ℕ} (hb : BlockEstimate D B) :
    (D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n)).card ≤ 21 * B := by
  obtain ⟨w, m, G, err, E, hs, hw, hm, hc, hE, hlower⟩ := hb
  obtain ⟨L, hL, hleft⟩ := restrict_comparison hc 7 (restrictCubes 13 w) (restrict_majorized hw 13)
  obtain ⟨R, hR, hright⟩ := restrict_comparison hc 13 (restrictCubes 7 m) (restrict_majorized hm 7)
  have cover : D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n) ⊆ L ∪ R ∪ E := by
    intro n hn
    obtain ⟨hnD, h6, hloc, hbad⟩ := Finset.mem_filter.mp hn
    by_contra hout
    simp only [Finset.mem_union, not_or] at hout
    have hadm : n ∈ D.filter (fun k => Nat.mod k 6 = 4 ∧ Compatible k) :=
      Finset.mem_filter.mpr ⟨hnD, h6, hloc⟩
    have h₁ := hleft n hadm hout.1.1
    have h₂ := hright n hadm hout.1.2
    rw [convolution_comm (restrictCubes 13 m), convolution_comm (restrictCubes 13 w)] at h₂
    exact hbad (represented_of_positive hs (by linarith [hlower n hnD h6 hloc hout.2]))
  calc
    _ ≤ (L ∪ R ∪ E).card := Finset.card_le_card cover
    _ ≤ (L ∪ R).card + E.card := Finset.card_union_le _ _
    _ ≤ L.card + R.card + E.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 21 * B := by omega


/-- A power saving for the sieve comparison and the model gives the same exponent for the
frozen statement. Both analytic estimates are explicit inputs to this reduction. -/
theorem of_block_estimates {δ C : ℝ} {T : ℕ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hC : 0 < C)
    (h : ∀ X : ℕ, T ≤ X → ∃ B : ℕ,
      (B : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) ∧ BlockEstimate (Finset.Icc X (2 * X)) B) :
    (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => Nat.mod n 6=4 ∧ (∃ a b : ℕ, a<91 ∧ b<91 ∧ (a*(a+2)*b*(b+2)).Coprime 91 ∧ Nat.mod (a+b) 91=Nat.mod n 91 ∧ (∃ u : ℕ, Nat.mod (u^3) 7=Nat.mod a 7) ∧ (∃ v : ℕ, Nat.mod (v^3) 13=Nat.mod b 13)) ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ (∃ u : ℕ, Nat.mod (u^3) 7=Nat.mod p 7) ∧ (∃ v : ℕ, Nat.mod (v^3) 13=Nat.mod q 13)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
  refine ⟨δ, 21 * C, hδ, hδ₁, by positivity, T, ?_⟩
  intro X hX
  obtain ⟨B, hB, hb⟩ := h X hX
  have hcard : (((Finset.Icc X (2 * X)).filter
      (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n)).card : ℝ) ≤ 21 * (B : ℝ) := by
    exact_mod_cast exception_card_le hb
  exact hcard.trans (by linarith only [hB] : 21 * (B : ℝ) ≤ (21 * C) * (X : ℝ) ^ (1 - δ))

end

end Conjectures.Goldbach.ChenCubicResidueSummands
