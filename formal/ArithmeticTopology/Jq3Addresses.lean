import ArithmeticTopology.Jq3RationalModel

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.Jq3Addresses
open Jq3Margins

theorem admissible_R0C0 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C0 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C1 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C1 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C1,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C2 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C2 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C3 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C3 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C4 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C4 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C5 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C5 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C5,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C6 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C6 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C6,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C7 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C7 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C8 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C8 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C8,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C9 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C9 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C9,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C10 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C10 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C10,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C11 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C11 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C11,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C12 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C12 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C12,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C13 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C13 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C13,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C14 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C14 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C14,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C15 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C15 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C15,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C16 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C16 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C16,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C17 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C17 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C17,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R0C18 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR0C18 k,|d|≤order0 k*(order0 k-1) := by
  intro d hd
  simp only [wordR0C18,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order0]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C0 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C0 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C1 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C1 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C1,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C2 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C2 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C3 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C3 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C4 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C4 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C5 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C5 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C5,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C6 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C6 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C6,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C7 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C7 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C8 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C8 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C8,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C9 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C9 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C9,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C10 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C10 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C10,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C11 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C11 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C11,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C12 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C12 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C12,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C13 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C13 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C13,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C14 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C14 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C14,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C15 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C15 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C15,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C16 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C16 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C16,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R1C17 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR1C17 k,|d|≤order1 k*(order1 k-1) := by
  intro d hd
  simp only [wordR1C17,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order1]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C0 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C0 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C1 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C1 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C1,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C2 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C2 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C3 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C3 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C4 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C4 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C5 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C5 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C5,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C6 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C6 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C6,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C7 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C7 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C8 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C8 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C8,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C9 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C9 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C9,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C10 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C10 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C10,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C11 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C11 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C11,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C12 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C12 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C12,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C13 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C13 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C13,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C14 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C14 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C14,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C15 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C15 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C15,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C16 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C16 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C16,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C17 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C17 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C17,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R2C18 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR2C18 k,|d|≤order2 k*(order2 k-1) := by
  intro d hd
  simp only [wordR2C18,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order2]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C0 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C0 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C0,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C1 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C1 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C1,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C2 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C2 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C2,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C3 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C3 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C3,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C4 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C4 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C4,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C5 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C5 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C5,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C6 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C6 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C6,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C7 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C7 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C7,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C8 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C8 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C8,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C9 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C9 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C9,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C10 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C10 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C10,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C11 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C11 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C11,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C12 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C12 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C12,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C13 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C13 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C13,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C14 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C14 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C14,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C15 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C15 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C15,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C16 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C16 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C16,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C17 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C17 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C17,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C18 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C18 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C18,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C19 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C19 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C19,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C20 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C20 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C20,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

theorem admissible_R3C21 {k:ℤ} (hk:0≤k) :
    ∀d∈wordR3C21 k,|d|≤order3 k*(order3 k-1) := by
  intro d hd
  simp only [wordR3C21,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [abs_le]
    dsimp [order3]
    constructor <;> nlinarith [sq_nonneg k]

end ArithmeticTopology.Jq3Addresses
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C0
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C1
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C2
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C3
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C4
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C5
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C6
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C7
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C8
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C9
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C10
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C11
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C12
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C13
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C14
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C15
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C16
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C17
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R0C18
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C0
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C1
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C2
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C3
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C4
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C5
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C6
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C7
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C8
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C9
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C10
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C11
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C12
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C13
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C14
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C15
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C16
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R1C17
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C0
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C1
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C2
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C3
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C4
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C5
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C6
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C7
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C8
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C9
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C10
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C11
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C12
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C13
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C14
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C15
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C16
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C17
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R2C18
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C0
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C1
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C2
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C3
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C4
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C5
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C6
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C7
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C8
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C9
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C10
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C11
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C12
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C13
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C14
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C15
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C16
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C17
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C18
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C19
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C20
#print axioms ArithmeticTopology.Jq3Addresses.admissible_R3C21
