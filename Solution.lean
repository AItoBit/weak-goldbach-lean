module

public import Mathlib

@[expose] public section

namespace GoldbachCertificates

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem binary200 (n : ℕ) (h : Even n) (lo : 4 ≤ n) (hi : n ≤ 200) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := h
  by_cases h102 : n < 102
  · by_cases h52 : n < 52
    · by_cases h28 : n < 28
      · by_cases h16 : n < 16
        · by_cases h10 : n < 10
          · by_cases h6 : n < 6
            · exact ⟨2, 2, by norm_num, by norm_num, by omega⟩
            · by_cases h8 : n < 8
              · exact ⟨3, 3, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 5, by norm_num, by norm_num, by omega⟩
          · by_cases h12 : n < 12
            · exact ⟨3, 7, by norm_num, by norm_num, by omega⟩
            · by_cases h14 : n < 14
              · exact ⟨5, 7, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 11, by norm_num, by norm_num, by omega⟩
        · by_cases h22 : n < 22
          · by_cases h18 : n < 18
            · exact ⟨3, 13, by norm_num, by norm_num, by omega⟩
            · by_cases h20 : n < 20
              · exact ⟨5, 13, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 17, by norm_num, by norm_num, by omega⟩
          · by_cases h24 : n < 24
            · exact ⟨3, 19, by norm_num, by norm_num, by omega⟩
            · by_cases h26 : n < 26
              · exact ⟨5, 19, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 23, by norm_num, by norm_num, by omega⟩
      · by_cases h40 : n < 40
        · by_cases h34 : n < 34
          · by_cases h30 : n < 30
            · exact ⟨5, 23, by norm_num, by norm_num, by omega⟩
            · by_cases h32 : n < 32
              · exact ⟨7, 23, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 29, by norm_num, by norm_num, by omega⟩
          · by_cases h36 : n < 36
            · exact ⟨3, 31, by norm_num, by norm_num, by omega⟩
            · by_cases h38 : n < 38
              · exact ⟨5, 31, by norm_num, by norm_num, by omega⟩
              · exact ⟨7, 31, by norm_num, by norm_num, by omega⟩
        · by_cases h46 : n < 46
          · by_cases h42 : n < 42
            · exact ⟨3, 37, by norm_num, by norm_num, by omega⟩
            · by_cases h44 : n < 44
              · exact ⟨5, 37, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 41, by norm_num, by norm_num, by omega⟩
          · by_cases h48 : n < 48
            · exact ⟨3, 43, by norm_num, by norm_num, by omega⟩
            · by_cases h50 : n < 50
              · exact ⟨5, 43, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 47, by norm_num, by norm_num, by omega⟩
    · by_cases h76 : n < 76
      · by_cases h64 : n < 64
        · by_cases h58 : n < 58
          · by_cases h54 : n < 54
            · exact ⟨5, 47, by norm_num, by norm_num, by omega⟩
            · by_cases h56 : n < 56
              · exact ⟨7, 47, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 53, by norm_num, by norm_num, by omega⟩
          · by_cases h60 : n < 60
            · exact ⟨5, 53, by norm_num, by norm_num, by omega⟩
            · by_cases h62 : n < 62
              · exact ⟨7, 53, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 59, by norm_num, by norm_num, by omega⟩
        · by_cases h70 : n < 70
          · by_cases h66 : n < 66
            · exact ⟨3, 61, by norm_num, by norm_num, by omega⟩
            · by_cases h68 : n < 68
              · exact ⟨5, 61, by norm_num, by norm_num, by omega⟩
              · exact ⟨7, 61, by norm_num, by norm_num, by omega⟩
          · by_cases h72 : n < 72
            · exact ⟨3, 67, by norm_num, by norm_num, by omega⟩
            · by_cases h74 : n < 74
              · exact ⟨5, 67, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 71, by norm_num, by norm_num, by omega⟩
      · by_cases h88 : n < 88
        · by_cases h82 : n < 82
          · by_cases h78 : n < 78
            · exact ⟨3, 73, by norm_num, by norm_num, by omega⟩
            · by_cases h80 : n < 80
              · exact ⟨5, 73, by norm_num, by norm_num, by omega⟩
              · exact ⟨7, 73, by norm_num, by norm_num, by omega⟩
          · by_cases h84 : n < 84
            · exact ⟨3, 79, by norm_num, by norm_num, by omega⟩
            · by_cases h86 : n < 86
              · exact ⟨5, 79, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 83, by norm_num, by norm_num, by omega⟩
        · by_cases h94 : n < 94
          · by_cases h90 : n < 90
            · exact ⟨5, 83, by norm_num, by norm_num, by omega⟩
            · by_cases h92 : n < 92
              · exact ⟨7, 83, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 89, by norm_num, by norm_num, by omega⟩
          · by_cases h98 : n < 98
            · by_cases h96 : n < 96
              · exact ⟨5, 89, by norm_num, by norm_num, by omega⟩
              · exact ⟨7, 89, by norm_num, by norm_num, by omega⟩
            · by_cases h100 : n < 100
              · exact ⟨19, 79, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 97, by norm_num, by norm_num, by omega⟩
  · by_cases h152 : n < 152
    · by_cases h126 : n < 126
      · by_cases h114 : n < 114
        · by_cases h108 : n < 108
          · by_cases h104 : n < 104
            · exact ⟨5, 97, by norm_num, by norm_num, by omega⟩
            · by_cases h106 : n < 106
              · exact ⟨3, 101, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 103, by norm_num, by norm_num, by omega⟩
          · by_cases h110 : n < 110
            · exact ⟨5, 103, by norm_num, by norm_num, by omega⟩
            · by_cases h112 : n < 112
              · exact ⟨3, 107, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 109, by norm_num, by norm_num, by omega⟩
        · by_cases h120 : n < 120
          · by_cases h116 : n < 116
            · exact ⟨5, 109, by norm_num, by norm_num, by omega⟩
            · by_cases h118 : n < 118
              · exact ⟨3, 113, by norm_num, by norm_num, by omega⟩
              · exact ⟨5, 113, by norm_num, by norm_num, by omega⟩
          · by_cases h122 : n < 122
            · exact ⟨7, 113, by norm_num, by norm_num, by omega⟩
            · by_cases h124 : n < 124
              · exact ⟨13, 109, by norm_num, by norm_num, by omega⟩
              · exact ⟨11, 113, by norm_num, by norm_num, by omega⟩
      · by_cases h138 : n < 138
        · by_cases h132 : n < 132
          · by_cases h128 : n < 128
            · exact ⟨13, 113, by norm_num, by norm_num, by omega⟩
            · by_cases h130 : n < 130
              · exact ⟨19, 109, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 127, by norm_num, by norm_num, by omega⟩
          · by_cases h134 : n < 134
            · exact ⟨5, 127, by norm_num, by norm_num, by omega⟩
            · by_cases h136 : n < 136
              · exact ⟨3, 131, by norm_num, by norm_num, by omega⟩
              · exact ⟨5, 131, by norm_num, by norm_num, by omega⟩
        · by_cases h144 : n < 144
          · by_cases h140 : n < 140
            · exact ⟨7, 131, by norm_num, by norm_num, by omega⟩
            · by_cases h142 : n < 142
              · exact ⟨3, 137, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 139, by norm_num, by norm_num, by omega⟩
          · by_cases h148 : n < 148
            · by_cases h146 : n < 146
              · exact ⟨5, 139, by norm_num, by norm_num, by omega⟩
              · exact ⟨7, 139, by norm_num, by norm_num, by omega⟩
            · by_cases h150 : n < 150
              · exact ⟨11, 137, by norm_num, by norm_num, by omega⟩
              · exact ⟨11, 139, by norm_num, by norm_num, by omega⟩
    · by_cases h176 : n < 176
      · by_cases h164 : n < 164
        · by_cases h158 : n < 158
          · by_cases h154 : n < 154
            · exact ⟨3, 149, by norm_num, by norm_num, by omega⟩
            · by_cases h156 : n < 156
              · exact ⟨3, 151, by norm_num, by norm_num, by omega⟩
              · exact ⟨5, 151, by norm_num, by norm_num, by omega⟩
          · by_cases h160 : n < 160
            · exact ⟨7, 151, by norm_num, by norm_num, by omega⟩
            · by_cases h162 : n < 162
              · exact ⟨3, 157, by norm_num, by norm_num, by omega⟩
              · exact ⟨5, 157, by norm_num, by norm_num, by omega⟩
        · by_cases h170 : n < 170
          · by_cases h166 : n < 166
            · exact ⟨7, 157, by norm_num, by norm_num, by omega⟩
            · by_cases h168 : n < 168
              · exact ⟨3, 163, by norm_num, by norm_num, by omega⟩
              · exact ⟨5, 163, by norm_num, by norm_num, by omega⟩
          · by_cases h172 : n < 172
            · exact ⟨3, 167, by norm_num, by norm_num, by omega⟩
            · by_cases h174 : n < 174
              · exact ⟨5, 167, by norm_num, by norm_num, by omega⟩
              · exact ⟨7, 167, by norm_num, by norm_num, by omega⟩
      · by_cases h188 : n < 188
        · by_cases h182 : n < 182
          · by_cases h178 : n < 178
            · exact ⟨3, 173, by norm_num, by norm_num, by omega⟩
            · by_cases h180 : n < 180
              · exact ⟨5, 173, by norm_num, by norm_num, by omega⟩
              · exact ⟨7, 173, by norm_num, by norm_num, by omega⟩
          · by_cases h184 : n < 184
            · exact ⟨3, 179, by norm_num, by norm_num, by omega⟩
            · by_cases h186 : n < 186
              · exact ⟨3, 181, by norm_num, by norm_num, by omega⟩
              · exact ⟨5, 181, by norm_num, by norm_num, by omega⟩
        · by_cases h194 : n < 194
          · by_cases h190 : n < 190
            · exact ⟨7, 181, by norm_num, by norm_num, by omega⟩
            · by_cases h192 : n < 192
              · exact ⟨11, 179, by norm_num, by norm_num, by omega⟩
              · exact ⟨11, 181, by norm_num, by norm_num, by omega⟩
          · by_cases h198 : n < 198
            · by_cases h196 : n < 196
              · exact ⟨3, 191, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 193, by norm_num, by norm_num, by omega⟩
            · by_cases h200 : n < 200
              · exact ⟨5, 193, by norm_num, by norm_num, by omega⟩
              · exact ⟨3, 197, by norm_num, by norm_num, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem ladder (n : ℕ) (ho : Odd n) (lo : 7 ≤ n) (hi : n ≤ 10001) :
    ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p + 4 ≤ n ∧ n ≤ p + 200 := by
  have step (p : ℕ) (hp : Nat.Prime p) (ho : Odd p) (l : p + 4 ≤ n) (u : n ≤ p + 200) :
      ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p + 4 ≤ n ∧ n ≤ p + 200 :=
    ⟨p, hp, ho, l, u⟩
  obtain ⟨k, hk⟩ := ho
  by_cases h5091 : n < 5091
  · by_cases h2543 : n < 2543
    · by_cases h1185 : n < 1185
      · by_cases h599 : n < 599
        · by_cases h205 : n < 205
          · exact step 3 (by norm_num) ⟨1, by decide⟩ (by omega) (by omega)
          · by_cases h401 : n < 401
            · exact step 199 (by norm_num) ⟨99, by decide⟩ (by omega) (by omega)
            · exact step 397 (by norm_num) ⟨198, by decide⟩ (by omega) (by omega)
        · by_cases h795 : n < 795
          · exact step 593 (by norm_num) ⟨296, by decide⟩ (by omega) (by omega)
          · by_cases h989 : n < 989
            · exact step 787 (by norm_num) ⟨393, by decide⟩ (by omega) (by omega)
            · exact step 983 (by norm_num) ⟨491, by decide⟩ (by omega) (by omega)
      · by_cases h1773 : n < 1773
        · by_cases h1383 : n < 1383
          · exact step 1181 (by norm_num) ⟨590, by decide⟩ (by omega) (by omega)
          · by_cases h1575 : n < 1575
            · exact step 1373 (by norm_num) ⟨686, by decide⟩ (by omega) (by omega)
            · exact step 1571 (by norm_num) ⟨785, by decide⟩ (by omega) (by omega)
        · by_cases h2153 : n < 2153
          · by_cases h1961 : n < 1961
            · exact step 1759 (by norm_num) ⟨879, by decide⟩ (by omega) (by omega)
            · exact step 1951 (by norm_num) ⟨975, by decide⟩ (by omega) (by omega)
          · by_cases h2345 : n < 2345
            · exact step 2143 (by norm_num) ⟨1071, by decide⟩ (by omega) (by omega)
            · exact step 2341 (by norm_num) ⟨1170, by decide⟩ (by omega) (by omega)
    · by_cases h3719 : n < 3719
      · by_cases h3129 : n < 3129
        · by_cases h2741 : n < 2741
          · exact step 2539 (by norm_num) ⟨1269, by decide⟩ (by omega) (by omega)
          · by_cases h2933 : n < 2933
            · exact step 2731 (by norm_num) ⟨1365, by decide⟩ (by omega) (by omega)
            · exact step 2927 (by norm_num) ⟨1463, by decide⟩ (by omega) (by omega)
        · by_cases h3323 : n < 3323
          · exact step 3121 (by norm_num) ⟨1560, by decide⟩ (by omega) (by omega)
          · by_cases h3521 : n < 3521
            · exact step 3319 (by norm_num) ⟨1659, by decide⟩ (by omega) (by omega)
            · exact step 3517 (by norm_num) ⟨1758, by decide⟩ (by omega) (by omega)
      · by_cases h4301 : n < 4301
        · by_cases h3911 : n < 3911
          · exact step 3709 (by norm_num) ⟨1854, by decide⟩ (by omega) (by omega)
          · by_cases h4109 : n < 4109
            · exact step 3907 (by norm_num) ⟨1953, by decide⟩ (by omega) (by omega)
            · exact step 4099 (by norm_num) ⟨2049, by decide⟩ (by omega) (by omega)
        · by_cases h4695 : n < 4695
          · by_cases h4499 : n < 4499
            · exact step 4297 (by norm_num) ⟨2148, by decide⟩ (by omega) (by omega)
            · exact step 4493 (by norm_num) ⟨2246, by decide⟩ (by omega) (by omega)
          · by_cases h4893 : n < 4893
            · exact step 4691 (by norm_num) ⟨2345, by decide⟩ (by omega) (by omega)
            · exact step 4889 (by norm_num) ⟨2444, by decide⟩ (by omega) (by omega)
  · by_cases h7571 : n < 7571
    · by_cases h6255 : n < 6255
      · by_cases h5681 : n < 5681
        · by_cases h5289 : n < 5289
          · exact step 5087 (by norm_num) ⟨2543, by decide⟩ (by omega) (by omega)
          · by_cases h5483 : n < 5483
            · exact step 5281 (by norm_num) ⟨2640, by decide⟩ (by omega) (by omega)
            · exact step 5479 (by norm_num) ⟨2739, by decide⟩ (by omega) (by omega)
        · by_cases h5871 : n < 5871
          · exact step 5669 (by norm_num) ⟨2834, by decide⟩ (by omega) (by omega)
          · by_cases h6069 : n < 6069
            · exact step 5867 (by norm_num) ⟨2933, by decide⟩ (by omega) (by omega)
            · exact step 6053 (by norm_num) ⟨3026, by decide⟩ (by omega) (by omega)
      · by_cases h6821 : n < 6821
        · by_cases h6449 : n < 6449
          · exact step 6247 (by norm_num) ⟨3123, by decide⟩ (by omega) (by omega)
          · by_cases h6629 : n < 6629
            · exact step 6427 (by norm_num) ⟨3213, by decide⟩ (by omega) (by omega)
            · exact step 6619 (by norm_num) ⟨3309, by decide⟩ (by omega) (by omega)
        · by_cases h7203 : n < 7203
          · by_cases h7005 : n < 7005
            · exact step 6803 (by norm_num) ⟨3401, by decide⟩ (by omega) (by omega)
            · exact step 7001 (by norm_num) ⟨3500, by decide⟩ (by omega) (by omega)
          · by_cases h7395 : n < 7395
            · exact step 7193 (by norm_num) ⟨3596, by decide⟩ (by omega) (by omega)
            · exact step 7369 (by norm_num) ⟨3684, by decide⟩ (by omega) (by omega)
    · by_cases h8729 : n < 8729
      · by_cases h8153 : n < 8153
        · by_cases h7763 : n < 7763
          · exact step 7561 (by norm_num) ⟨3780, by decide⟩ (by omega) (by omega)
          · by_cases h7961 : n < 7961
            · exact step 7759 (by norm_num) ⟨3879, by decide⟩ (by omega) (by omega)
            · exact step 7951 (by norm_num) ⟨3975, by decide⟩ (by omega) (by omega)
        · by_cases h8349 : n < 8349
          · exact step 8147 (by norm_num) ⟨4073, by decide⟩ (by omega) (by omega)
          · by_cases h8531 : n < 8531
            · exact step 8329 (by norm_num) ⟨4164, by decide⟩ (by omega) (by omega)
            · exact step 8527 (by norm_num) ⟨4263, by decide⟩ (by omega) (by omega)
      · by_cases h9293 : n < 9293
        · by_cases h8921 : n < 8921
          · exact step 8719 (by norm_num) ⟨4359, by decide⟩ (by omega) (by omega)
          · by_cases h9095 : n < 9095
            · exact step 8893 (by norm_num) ⟨4446, by decide⟩ (by omega) (by omega)
            · exact step 9091 (by norm_num) ⟨4545, by decide⟩ (by omega) (by omega)
        · by_cases h9681 : n < 9681
          · by_cases h9485 : n < 9485
            · exact step 9283 (by norm_num) ⟨4641, by decide⟩ (by omega) (by omega)
            · exact step 9479 (by norm_num) ⟨4739, by decide⟩ (by omega) (by omega)
          · by_cases h9879 : n < 9879
            · exact step 9677 (by norm_num) ⟨4838, by decide⟩ (by omega) (by omega)
            · exact step 9871 (by norm_num) ⟨4935, by decide⟩ (by omega) (by omega)

theorem odd_up_to_10001 (n : ℕ) (hn : 1 < n) (ho : Odd n) (hi : n ≤ 10001) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n := by
  by_cases h : 7 ≤ n
  · obtain ⟨r, hr, hor, hl, hu⟩ := ladder n ho h hi
    obtain ⟨i, hi'⟩ := ho
    obtain ⟨j, hj⟩ := hor
    have he : Even (n-r) := ⟨i-j, by omega⟩
    obtain ⟨p, q, hp, hq, heq⟩ := binary200 (n-r) he (by omega) (by omega)
    refine ⟨Multiset.cons p (Multiset.cons q ({r} : Multiset ℕ)), by simp, ?_, ?_⟩
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hr
    · simp only [Multiset.sum_cons, Multiset.sum_singleton]
      omega
  · obtain ⟨k, hk⟩ := ho
    have hp : Nat.Prime n := by
      have : n = 3 ∨ n = 5 := by omega
      rcases this with rfl | rfl <;> decide
    refine ⟨{n}, by simp, ?_, by simp⟩
    intro x hx
    rw [Multiset.mem_singleton] at hx
    exact hx.symm ▸ hp

end GoldbachCertificates
