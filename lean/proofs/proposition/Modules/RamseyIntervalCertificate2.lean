import RamseyIntervalCore

private def ramseyMidpoint7Paths0 : List (RamseyCell 22) := [
  ⟨(4427/6400), [(8,1), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(69183/51200), [(8,1), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(109519/51200), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(29971/10240), [(6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(377861/108800), [(6,1), (5,1), (4,1), (3,1), (7,2), (1,1)]⟩,
  ⟨(215119/51200), [(5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(209423/44800), [(8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(368341/70400), [(8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(73163/12800), [(4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(320719/51200), [(7,2), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(88701/12800), [(7,2), (9,3), (13,5), (21,10), (8,3), (1,1)]⟩,
  ⟨(90479/12800), [(15,6), (6,2), (2,1), (19,9), (1,1)]⟩
]
private theorem ramseyMidpoint7Paths0_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (90479/12800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint7Paths0 = true := by decide +kernel

private def ramseyMidpoint7Paths1 : List (RamseyCell 22) := [
  ⟨(350223/44800), [(11,4), (6,2), (8,3), (5,2), (1,1), (4,2)]⟩,
  ⟨(401391/51200), [(6,2), (8,3), (5,2), (1,1), (4,2)]⟩,
  ⟨(441727/51200), [(6,2), (14,6), (10,4), (5,2), (7,3), (4,2)]⟩,
  ⟨(11813/1280), [(10,4), (15,7), (5,2), (7,3), (4,2), (6,3)]⟩,
  ⟨(60223/6400), [(15,7), (5,2), (9,4), (1,1), (6,3)]⟩,
  ⟨(64107/6400), [(3,1), (5,2), (9,4), (14,7), (12,6), (10,5)]⟩,
  ⟨(13053/1280), [(5,2), (14,7), (4,2), (8,4)]⟩,
  ⟨(1176719/108800), [(5,2), (2,1), (4,2), (8,4), (13,7), (3,2)]⟩,
  ⟨(219883/19200), [(18,10), (19,11), (20,12), (21,13), (17,10), (3,2)]⟩,
  ⟨(612591/51200), [(12,6), (20,12), (10,5), (6,3), (1,1), (3,2)]⟩,
  ⟨(48869/3840), [(10,5), (17,10), (18,11), (19,12), (9,5), (5,3)]⟩,
  ⟨(85433/6400), [(8,4), (11,6), (15,9), (9,5), (7,4), (10,6)]⟩
]
private theorem ramseyMidpoint7Paths1_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (85433/6400) (⟨0, by decide⟩ : Fin 22) (90479/12800)
      ramseyMidpoint7Paths1 = true := by decide +kernel

private def ramseyMidpoint7Paths2 : List (RamseyCell 22) := [
  ⟨(178763/12800), [(4,2), (9,5), (7,4), (10,6), (14,9), (8,5)]⟩,
  ⟨(189799/12800), [(12,7), (17,11), (13,8), (10,6), (3,2), (8,5), (6,4)]⟩,
  ⟨(295513/19200), [(13,8), (14,9), (15,10), (16,11), (12,8), (6,4)]⟩,
  ⟨(310639/19200), [(10,6), (15,10), (11,7), (8,5), (12,8), (6,4), (4,3)]⟩,
  ⟨(65153/3840), [(11,7), (12,8), (13,9), (14,10), (10,7), (7,5)]⟩,
  ⟨(112547/6400), [(12,8), (13,9), (3,2), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(117589/6400), [(14,10), (16,12), (10,7), (11,8), (12,9), (2,2)]⟩,
  ⟨(122631/6400), [(10,7), (11,8), (1,1), (4,3), (8,6), (2,2)]⟩,
  ⟨(127673/6400), [(6,4), (12,9), (14,11), (8,6), (9,7), (10,8)]⟩,
  ⟨(26483/1280), [(7,5), (8,6), (9,7), (5,4), (2,2), (6,5)]⟩,
  ⟨(274279/12800), [(8,6), (4,3), (10,8), (12,10), (6,5), (7,6)]⟩,
  ⟨(425293/19200), [(9,7), (11,9), (5,4), (6,5), (7,6), (3,3)]⟩
]
private theorem ramseyMidpoint7Paths2_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (425293/19200) (⟨0, by decide⟩ : Fin 22) (85433/6400)
      ramseyMidpoint7Paths2 = true := by decide +kernel

private def ramseyMidpoint7Paths3 : List (RamseyCell 22) := [
  ⟨(2750353/121600), [(4,3), (1,1), (6,5), (7,6), (3,3)]⟩,
  ⟨(440419/19200), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(1190447/51200), [(5,4), (6,5), (7,6), (8,7), (3,3)]⟩,
  ⟨(513881/21760), [(5,4), (1,1), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(1230783/51200), [(5,4), (6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(2655119/108800), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(1271119/51200), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(2740833/108800), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(262291/10240), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(2826547/108800), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(1351791/51200), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(2912261/108800), [(1,1), (2,2), (13,13), (18,19), (17,18)]⟩
]
private theorem ramseyMidpoint7Paths3_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (2912261/108800) (⟨0, by decide⟩ : Fin 22) (425293/19200)
      ramseyMidpoint7Paths3 = true := by decide +kernel

private def ramseyMidpoint7Paths4 : List (RamseyCell 22) := [
  ⟨(1392127/51200), [(1,1), (2,2), (12,12), (9,9), (16,17)]⟩,
  ⟨(177071/6400), [(1,1), (12,12), (17,18), (16,17), (15,16), (19,21)]⟩,
  ⟨(3479751/121600), [(12,12), (20,22), (16,17), (15,16), (14,15), (13,14), (17,19)]⟩,
  ⟨(3575549/121600), [(10,10), (15,16), (14,15), (13,14), (12,13), (16,18), (19,22)]⟩,
  ⟨(503127/16640), [(14,15), (13,14), (12,13), (11,12), (10,11), (9,10)]⟩,
  ⟨(2581181/83200), [(6,6), (12,13), (11,12), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(40563/1280), [(11,12), (10,11), (9,10), (8,9), (16,19), (6,7)]⟩,
  ⟨(415397/12800), [(10,11), (9,10), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨33, [(9,10), (8,9), (7,8), (6,7), (4,5)]⟩
]
private theorem ramseyMidpoint7Paths4_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) (2912261/108800)
      ramseyMidpoint7Paths4 = true := by decide +kernel

private def ramseyMidpoint7Join0 := ramseyMidpoint7Paths0 ++ ramseyMidpoint7Paths1
private theorem ramseyMidpoint7Join0_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (85433/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint7Join0 = true := ramseyCellCheck_append ramseyMidpoint7Paths0_checked ramseyMidpoint7Paths1_checked

private def ramseyMidpoint7Join1 := ramseyMidpoint7Paths2 ++ ramseyMidpoint7Paths3
private theorem ramseyMidpoint7Join1_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (2912261/108800) (⟨0, by decide⟩ : Fin 22) (85433/6400)
      ramseyMidpoint7Join1 = true := ramseyCellCheck_append ramseyMidpoint7Paths2_checked ramseyMidpoint7Paths3_checked

private def ramseyMidpoint7Join2 := ramseyMidpoint7Join0 ++ ramseyMidpoint7Join1
private theorem ramseyMidpoint7Join2_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) (2912261/108800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint7Join2 = true := ramseyCellCheck_append ramseyMidpoint7Join0_checked ramseyMidpoint7Join1_checked

private def ramseyMidpoint7Join3 := ramseyMidpoint7Join2 ++ ramseyMidpoint7Paths4
private theorem ramseyMidpoint7Join3_checked :
    ramseyCellCheck 33 (2521/6400) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint7Join3 = true := ramseyCellCheck_append ramseyMidpoint7Join2_checked ramseyMidpoint7Paths4_checked

private theorem ramseyMidpoint7 : ramseyMaxGap 33 22 (2521/6400) ≤ (5043/640) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint7Join3_checked
  have h := ramseyBound_of_numericCover 33 (2521/6400) (5043/640) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab7 :
    ∀ u ∈ Set.Icc ((1257/3200) : ℝ) (79/200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (1257/3200) (79/200)
  convert ramseyMidpoint7 using 1 <;> norm_num

private def ramseyMidpoint8Paths0 : List (RamseyCell 22) := [
  ⟨(1937/3200), [(8,1), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(32383/25600), [(8,1), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(52719/25600), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(14611/5120), [(6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(185511/54400), [(12,3), (5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(105519/25600), [(5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(309119/67200), [(8,2), (15,5), (10,3), (12,4), (9,3)]⟩,
  ⟨(181591/35200), [(8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(36123/6400), [(4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(158319/25600), [(7,2), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(7959/1280), [(7,2), (3,1), (20,9), (2,1), (1,1)]⟩,
  ⟨(132103/19200), [(7,2), (17,7), (9,3), (13,5), (18,8), (8,3), (1,1)]⟩
]
private theorem ramseyMidpoint8Paths0_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (132103/19200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint8Paths0 = true := by decide +kernel

private def ramseyMidpoint8Paths1 : List (RamseyCell 22) := [
  ⟨(44879/6400), [(15,6), (6,2), (2,1), (19,9), (1,1)]⟩,
  ⟨(74491/9600), [(11,4), (6,2), (16,7), (8,3), (5,2), (1,1), (4,2)]⟩,
  ⟨(219327/25600), [(6,2), (14,6), (17,8), (21,11), (15,7), (7,3), (4,2)]⟩,
  ⟨(89417/9600), [(10,4), (15,7), (5,2), (13,6), (16,8), (20,11), (14,7), (6,3)]⟩,
  ⟨(243583/25600), [(15,7), (19,10), (5,2), (9,4), (4,2), (6,3)]⟩,
  ⟨(6481/640), [(13,6), (11,5), (14,7), (4,2), (1,1), (8,4)]⟩,
  ⟨(263919/25600), [(5,2), (14,7), (18,10), (4,2), (8,4), (3,2)]⟩,
  ⟨(731519/67200), [(7,3), (2,1), (12,6), (10,5), (13,7), (3,2)]⟩,
  ⟨(326699/28800), [(18,10), (19,11), (20,12), (21,13), (17,10), (3,2)]⟩,
  ⟨(304591/25600), [(12,6), (20,12), (10,5), (6,3), (1,1), (3,2)]⟩,
  ⟨(72887/5760), [(10,5), (17,10), (18,11), (19,12), (9,5), (5,3)]⟩,
  ⟨(42573/3200), [(8,4), (11,6), (15,9), (9,5), (1,1), (3,2), (10,6)]⟩
]
private theorem ramseyMidpoint8Paths1_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (42573/3200) (⟨0, by decide⟩ : Fin 22) (132103/19200)
      ramseyMidpoint8Paths1 = true := by decide +kernel

private def ramseyMidpoint8Paths2 : List (RamseyCell 22) := [
  ⟨(88923/6400), [(4,2), (9,5), (7,4), (10,6), (19,13), (8,5)]⟩,
  ⟨(94399/6400), [(12,7), (17,11), (18,12), (19,13), (14,9), (15,10), (16,11)]⟩,
  ⟨(441089/28800), [(13,8), (14,9), (15,10), (16,11), (17,12), (6,4)]⟩,
  ⟨(463967/28800), [(10,6), (15,10), (11,7), (8,5), (12,8), (6,4), (4,3)]⟩,
  ⟨(97369/5760), [(11,7), (12,8), (13,9), (14,10), (10,7), (7,5)]⟩,
  ⟨(56067/3200), [(12,8), (13,9), (3,2), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(45899/2560), [(14,10), (3,2), (1,1), (4,3), (2,2)]⟩,
  ⟨(178333/9600), [(9,6), (10,7), (11,8), (12,9), (13,10), (2,2)]⟩,
  ⟨(185959/9600), [(6,4), (11,8), (12,9), (13,10), (21,18), (17,14), (2,2)]⟩,
  ⟨(38717/1920), [(3,2), (7,5), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(536127/25600), [(7,5), (8,6), (9,7), (10,8), (11,9), (12,10), (15,13)]⟩,
  ⟨(83447/3840), [(8,6), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩
]
private theorem ramseyMidpoint8Paths2_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (83447/3840) (⟨0, by decide⟩ : Fin 22) (42573/3200)
      ramseyMidpoint8Paths2 = true := by decide +kernel

private def ramseyMidpoint8Paths3 : List (RamseyCell 22) := [
  ⟨(502499/22400), [(4,3), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(658357/28800), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(592847/25600), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(255971/10880), [(5,4), (1,1), (7,6), (8,7), (3,3), (4,4)]⟩,
  ⟨(613183/25600), [(5,4), (6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(1323069/54400), [(6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(633519/25600), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(1366283/54400), [(6,5), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(130771/5120), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(1409497/54400), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(674191/25600), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(1452711/54400), [(16,16), (15,15), (14,14), (13,13), (18,19), (17,18)]⟩
]
private theorem ramseyMidpoint8Paths3_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (1452711/54400) (⟨0, by decide⟩ : Fin 22) (83447/3840)
      ramseyMidpoint8Paths3 = true := by decide +kernel

private def ramseyMidpoint8Paths4 : List (RamseyCell 22) := [
  ⟨(694527/25600), [(1,1), (2,2), (12,12), (9,9), (16,17)]⟩,
  ⟨(1677999/60800), [(14,14), (18,19), (21,23), (17,18), (16,17), (15,16), (19,21)]⟩,
  ⟨(1735301/60800), [(1,1), (3,3), (8,8), (15,16), (14,15), (13,14), (17,19)]⟩,
  ⟨(1032639/35200), [(10,10), (8,8), (14,15), (13,14), (12,13), (11,12)]⟩,
  ⟨(251077/8320), [(7,7), (13,14), (12,13), (11,12), (10,11), (9,10)]⟩,
  ⟨(99091/3200), [(6,6), (12,13), (11,12), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(60659/1920), [(11,12), (10,11), (9,10), (8,9), (16,19), (6,7)]⟩,
  ⟨(621391/19200), [(10,11), (9,10), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(2003803/60800), [(9,10), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨33, [(20,25), (7,8), (6,7), (10,12)]⟩
]
private theorem ramseyMidpoint8Paths4_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (1452711/54400)
      ramseyMidpoint8Paths4 = true := by decide +kernel

private def ramseyMidpoint8Join0 := ramseyMidpoint8Paths0 ++ ramseyMidpoint8Paths1
private theorem ramseyMidpoint8Join0_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (42573/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint8Join0 = true := ramseyCellCheck_append ramseyMidpoint8Paths0_checked ramseyMidpoint8Paths1_checked

private def ramseyMidpoint8Join1 := ramseyMidpoint8Paths2 ++ ramseyMidpoint8Paths3
private theorem ramseyMidpoint8Join1_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (1452711/54400) (⟨0, by decide⟩ : Fin 22) (42573/3200)
      ramseyMidpoint8Join1 = true := ramseyCellCheck_append ramseyMidpoint8Paths2_checked ramseyMidpoint8Paths3_checked

private def ramseyMidpoint8Join2 := ramseyMidpoint8Join0 ++ ramseyMidpoint8Join1
private theorem ramseyMidpoint8Join2_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) (1452711/54400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint8Join2 = true := ramseyCellCheck_append ramseyMidpoint8Join0_checked ramseyMidpoint8Join1_checked

private def ramseyMidpoint8Join3 := ramseyMidpoint8Join2 ++ ramseyMidpoint8Paths4
private theorem ramseyMidpoint8Join3_checked :
    ramseyCellCheck 33 (1271/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint8Join3 = true := ramseyCellCheck_append ramseyMidpoint8Join2_checked ramseyMidpoint8Paths4_checked

private theorem ramseyMidpoint8 : ramseyMaxGap 33 22 (1271/3200) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint8Join3_checked
  have h := ramseyBound_of_numericCover 33 (1271/3200) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab8 :
    ∀ u ∈ Set.Icc ((79/200) : ℝ) (639/1600), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (79/200) (639/1600)
  convert ramseyMidpoint8 using 1 <;> norm_num

private def ramseyMidpoint9Paths0 : List (RamseyCell 22) := [
  ⟨(1671/3200), [(8,1), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(3043/2560), [(8,1), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(5099/2560), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(1431/512), [(6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(3655/1024), [(12,3), (5,1), (4,1), (3,1), (7,2), (1,1)]⟩,
  ⟨(22387/5120), [(5,1), (11,3), (4,1), (3,1), (2,1), (6,2)]⟩,
  ⟨(48721/9600), [(8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(35563/6400), [(4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(31171/5120), [(7,2), (3,1), (6,2), (13,5), (5,2)]⟩,
  ⟨(26219/3840), [(7,2), (17,7), (9,3), (13,5), (18,8), (8,3), (1,1)]⟩,
  ⟨(8931/1280), [(15,6), (6,2), (2,1), (19,9), (1,1)]⟩,
  ⟨(73861/9600), [(11,4), (6,2), (16,7), (8,3), (5,2), (1,1), (7,3)]⟩
]
private theorem ramseyMidpoint9Paths0_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (73861/9600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint9Paths0 = true := by decide +kernel

private def ramseyMidpoint9Paths1 : List (RamseyCell 22) := [
  ⟨(43507/5120), [(6,2), (14,6), (10,4), (5,2), (15,7), (7,3), (4,2)]⟩,
  ⟨(29583/3200), [(10,4), (15,7), (5,2), (13,6), (9,4), (4,2), (14,7), (6,3)]⟩,
  ⟨(94981/9600), [(3,1), (19,10), (16,8), (9,4), (14,7), (12,6), (10,5)]⟩,
  ⟨(32153/3200), [(5,2), (14,7), (4,2), (8,4)]⟩,
  ⟨(115679/10880), [(11,5), (14,7), (18,10), (15,8), (8,4), (13,7), (3,2)]⟩,
  ⟨(64609/5760), [(9,4), (18,10), (19,11), (20,12), (21,13), (17,10), (11,6)]⟩,
  ⟨(12103/1024), [(12,6), (20,12), (10,5), (6,3), (1,1), (3,2)]⟩,
  ⟨(72383/5760), [(10,5), (17,10), (18,11), (19,12), (9,5), (5,3)]⟩,
  ⟨(77009/5760), [(8,4), (11,6), (15,9), (9,5), (16,10), (17,11), (18,12)]⟩,
  ⟨(1815/128), [(4,2), (16,10), (17,11), (7,4), (10,6), (14,9), (8,5)]⟩,
  ⟨(9589/640), [(9,5), (18,12), (20,14), (14,9), (15,10), (16,11), (6,4)]⟩,
  ⟨(50703/3200), [(7,4), (15,10), (5,3), (8,5), (12,8), (6,4), (4,3)]⟩
]
private theorem ramseyMidpoint9Paths1_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (50703/3200) (⟨0, by decide⟩ : Fin 22) (73861/9600)
      ramseyMidpoint9Paths1 = true := by decide +kernel

private def ramseyMidpoint9Paths2 : List (RamseyCell 22) := [
  ⟨(53273/3200), [(16,11), (18,13), (12,8), (13,9), (14,10), (4,3)]⟩,
  ⟨(55843/3200), [(12,8), (13,9), (3,2), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(45563/2560), [(14,10), (15,11), (10,7), (11,8), (12,9)]⟩,
  ⟨(106243/5760), [(9,6), (10,7), (11,8), (12,9), (13,10), (2,2)]⟩,
  ⟨(110869/5760), [(10,7), (11,8), (12,9), (4,3), (8,6), (2,2)]⟩,
  ⟨(33425/1664), [(3,2), (7,5), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(106867/5120), [(7,5), (8,6), (9,7), (10,8), (11,9), (6,5)]⟩,
  ⟨(82943/3840), [(8,6), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(126491/5760), [(9,7), (11,9), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(86027/3840), [(4,3), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(131117/5760), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(117987/5120), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩
]
private theorem ramseyMidpoint9Paths2_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (117987/5120) (⟨0, by decide⟩ : Fin 22) (50703/3200)
      ramseyMidpoint9Paths2 = true := by decide +kernel

private def ramseyMidpoint9Paths3 : List (RamseyCell 22) := [
  ⟨(254781/10880), [(5,4), (1,1), (7,6), (8,7), (3,3), (4,4)]⟩,
  ⟨(122099/5120), [(5,4), (6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(263519/10880), [(6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(126211/5120), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(272257/10880), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(130323/5120), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(56199/2176), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(26887/1024), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(289733/10880), [(1,1), (2,2), (3,3), (4,4), (8,8)]⟩,
  ⟨(138547/5120), [(1,1), (2,2), (12,12), (9,9), (16,17)]⟩,
  ⟨(334589/12160), [(14,14), (18,19), (12,12), (10,10), (16,17), (15,16), (19,21)]⟩,
  ⟨(21523/768), [(1,1), (11,11), (16,17), (15,16), (14,15), (18,20)]⟩
]
private theorem ramseyMidpoint9Paths3_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (21523/768) (⟨0, by decide⟩ : Fin 22) (117987/5120)
      ramseyMidpoint9Paths3 = true := by decide +kernel

private def ramseyMidpoint9Paths4 : List (RamseyCell 22) := [
  ⟨(73131/2560), [(11,11), (10,10), (15,16), (14,15), (13,14), (17,19)]⟩,
  ⟨(206189/7040), [(10,10), (8,8), (14,15), (13,14), (12,13), (11,12)]⟩,
  ⟨(77243/2560), [(7,7), (13,14), (12,13), (11,12), (10,11), (9,10)]⟩,
  ⟨(98643/3200), [(6,6), (12,13), (11,12), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(302161/9600), [(4,4), (11,12), (10,11), (9,10), (8,9), (16,19), (6,7)]⟩,
  ⟨(164339/5120), [(3,3), (10,11), (9,10), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(104701/3200), [(21,26), (16,19), (18,22), (15,18), (6,7), (4,5)]⟩,
  ⟨33, [(9,10), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩
]
private theorem ramseyMidpoint9Paths4_checked :
    ramseyCellCheck 33 (257/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (21523/768)
      ramseyMidpoint9Paths4 = true := by decide +kernel

private def ramseyMidpoint9Join0 := ramseyMidpoint9Paths0 ++ ramseyMidpoint9Paths1
private theorem ramseyMidpoint9Join0_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (50703/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint9Join0 = true := ramseyCellCheck_append ramseyMidpoint9Paths0_checked ramseyMidpoint9Paths1_checked

private def ramseyMidpoint9Join1 := ramseyMidpoint9Paths2 ++ ramseyMidpoint9Paths3
private theorem ramseyMidpoint9Join1_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (21523/768) (⟨0, by decide⟩ : Fin 22) (50703/3200)
      ramseyMidpoint9Join1 = true := ramseyCellCheck_append ramseyMidpoint9Paths2_checked ramseyMidpoint9Paths3_checked

private def ramseyMidpoint9Join2 := ramseyMidpoint9Join0 ++ ramseyMidpoint9Join1
private theorem ramseyMidpoint9Join2_checked :
    ramseyCellCheck 33 (257/640) (2483/320) (21523/768) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint9Join2 = true := ramseyCellCheck_append ramseyMidpoint9Join0_checked ramseyMidpoint9Join1_checked

private def ramseyMidpoint9Join3 := ramseyMidpoint9Join2 ++ ramseyMidpoint9Paths4
private theorem ramseyMidpoint9Join3_checked :
    ramseyCellCheck 33 (257/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint9Join3 = true := ramseyCellCheck_append ramseyMidpoint9Join2_checked ramseyMidpoint9Paths4_checked

private theorem ramseyMidpoint9 : ramseyMaxGap 33 22 (257/640) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint9Join3_checked
  have h := ramseyBound_of_numericCover 33 (257/640) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab9 :
    ∀ u ∈ Set.Icc ((639/1600) : ℝ) (323/800), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (639/1600) (323/800)
  convert ramseyMidpoint9 using 1 <;> norm_num

private def ramseyMidpoint10Paths0 : List (RamseyCell 22) := [
  ⟨(20707/27200), [(8,1), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(1977/1600), [(19,5), (14,3), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(5861/3200), [(7,1), (6,1), (5,1), (9,2), (3,1), (2,1)]⟩,
  ⟨(8473/3200), [(6,1), (5,1), (4,1), (8,2), (2,1)]⟩,
  ⟨(43983/12800), [(6,1), (12,3), (5,1), (4,1), (3,1), (7,2), (1,1)]⟩,
  ⟨(12733/3200), [(5,1), (11,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(48819/11200), [(11,3), (4,1), (3,1), (2,1), (9,3)]⟩,
  ⟨(16309/3200), [(8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(18921/3200), [(10,3), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(3871/640), [(7,2), (3,1), (20,9), (2,1), (5,2)]⟩,
  ⟨(21533/3200), [(7,2), (17,7), (9,3), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(21967/3200), [(15,6), (6,2), (2,1), (19,9), (1,1)]⟩
]
private theorem ramseyMidpoint10Paths0_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (21967/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint10Paths0 = true := by decide +kernel

private def ramseyMidpoint10Paths1 : List (RamseyCell 22) := [
  ⟨(96783/12800), [(11,4), (6,2), (16,7), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(107231/12800), [(6,2), (14,6), (17,8), (21,11), (15,7), (7,3), (4,2)]⟩,
  ⟨(14543/1600), [(10,4), (15,7), (5,2), (13,6), (16,8), (20,11), (14,7), (6,3)]⟩,
  ⟨(118239/12800), [(15,7), (19,10), (5,2), (9,4), (4,2), (6,3)]⟩,
  ⟨(15849/1600), [(3,1), (13,6), (5,2), (7,3), (14,7), (4,2), (12,6), (8,4)]⟩,
  ⟨(128687/12800), [(5,2), (14,7), (18,10), (4,2), (8,4), (3,2)]⟩,
  ⟨(17263/1600), [(11,5), (7,3), (2,1), (12,6), (19,11), (20,12), (21,13), (3,2)]⟩,
  ⟨(63061/5440), [(7,3), (19,11), (20,12), (10,5), (13,7), (17,10), (11,6), (3,2)]⟩,
  ⟨(39133/3200), [(16,9), (10,5), (2,1), (6,3), (11,6), (1,1), (3,2)]⟩,
  ⟨(12127/960), [(2,1), (11,6), (20,13), (9,5), (5,3)]⟩,
  ⟨(359709/27200), [(8,4), (6,3), (15,9), (9,5), (16,10), (17,11), (18,12)]⟩,
  ⟨(291983/20800), [(15,9), (16,10), (17,11), (7,4), (10,6), (14,9), (8,5)]⟩
]
private theorem ramseyMidpoint10Paths1_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (291983/20800) (⟨0, by decide⟩ : Fin 22) (21967/3200)
      ramseyMidpoint10Paths1 = true := by decide +kernel

private def ramseyMidpoint10Paths2 : List (RamseyCell 22) := [
  ⟨(308961/20800), [(17,11), (18,12), (20,14), (14,9), (15,10), (16,11), (6,4)]⟩,
  ⟨(325939/20800), [(2,1), (14,9), (15,10), (5,3), (8,5), (12,8), (6,4), (4,3)]⟩,
  ⟨(342917/20800), [(7,4), (16,11), (18,13), (12,8), (13,9), (14,10), (4,3)]⟩,
  ⟨(71979/4160), [(12,8), (13,9), (3,2), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(487511/27200), [(5,3), (9,6), (3,2), (10,7), (11,8), (12,9), (2,2)]⟩,
  ⟨(29329/1600), [(9,6), (3,2), (1,1), (4,3), (13,10), (2,2)]⟩,
  ⟨(6127/320), [(10,7), (11,8), (12,9), (4,3), (8,6), (2,2)]⟩,
  ⟨(31941/1600), [(3,2), (13,10), (15,12), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(265631/12800), [(7,5), (8,6), (9,7), (10,8), (2,2), (6,5)]⟩,
  ⟨(2737/128), [(8,6), (4,3), (10,8), (12,10), (6,5), (7,6)]⟩,
  ⟨(5543/256), [(9,7), (10,8), (5,4), (6,5), (7,6)]⟩,
  ⟨(71037/3200), [(9,7), (11,9), (5,4), (6,5), (7,6), (8,7)]⟩
]
private theorem ramseyMidpoint10Paths2_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (71037/3200) (⟨0, by decide⟩ : Fin 22) (291983/20800)
      ramseyMidpoint10Paths2 = true := by decide +kernel

private def ramseyMidpoint10Paths3 : List (RamseyCell 22) := [
  ⟨(143799/6400), [(4,3), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(292591/12800), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(149023/6400), [(5,4), (6,5), (7,6), (8,7), (3,3), (4,4)]⟩,
  ⟨(303039/12800), [(5,4), (1,1), (7,6), (9,8), (3,3), (4,4)]⟩,
  ⟨(154247/6400), [(5,4), (6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(313487/12800), [(6,5), (8,7), (2,2), (3,3), (4,4)]⟩,
  ⟨(159471/6400), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(64787/2560), [(7,6), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(32939/1280), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(334383/12800), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(169919/6400), [(1,1), (2,2), (3,3), (12,12), (8,8)]⟩,
  ⟨(344831/12800), [(1,1), (2,2), (12,12), (17,18), (16,17)]⟩
]
private theorem ramseyMidpoint10Paths3_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (344831/12800) (⟨0, by decide⟩ : Fin 22) (71037/3200)
      ramseyMidpoint10Paths3 = true := by decide +kernel

private def ramseyMidpoint10Paths4 : List (RamseyCell 22) := [
  ⟨(43807/1600), [(14,14), (13,13), (12,12), (10,10), (16,17), (15,16)]⟩,
  ⟨(89321/3200), [(1,1), (2,2), (3,3), (8,8), (15,16), (14,15), (21,24)]⟩,
  ⟨(860283/30400), [(1,1), (10,10), (15,16), (14,15), (13,14), (17,19)]⟩,
  ⟨(186431/6400), [(10,10), (8,8), (14,15), (13,14), (12,13), (11,12)]⟩,
  ⟨(38331/1280), [(7,7), (13,14), (12,13), (11,12), (10,11), (9,10)]⟩,
  ⟨(48947/1600), [(6,6), (12,13), (11,12), (10,11), (9,10), (8,9)]⟩,
  ⟨(50051/1600), [(4,4), (11,12), (10,11), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(50747/1600), [(11,12), (10,11), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(4145/128), [(10,11), (9,10), (8,9), (12,14), (6,7), (5,6)]⟩,
  ⟨33, [(9,10), (8,9), (7,8), (17,21), (14,17), (4,5)]⟩
]
private theorem ramseyMidpoint10Paths4_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (344831/12800)
      ramseyMidpoint10Paths4 = true := by decide +kernel

private def ramseyMidpoint10Join0 := ramseyMidpoint10Paths0 ++ ramseyMidpoint10Paths1
private theorem ramseyMidpoint10Join0_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (291983/20800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint10Join0 = true := ramseyCellCheck_append ramseyMidpoint10Paths0_checked ramseyMidpoint10Paths1_checked

private def ramseyMidpoint10Join1 := ramseyMidpoint10Paths2 ++ ramseyMidpoint10Paths3
private theorem ramseyMidpoint10Join1_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (344831/12800) (⟨0, by decide⟩ : Fin 22) (291983/20800)
      ramseyMidpoint10Join1 = true := ramseyCellCheck_append ramseyMidpoint10Paths2_checked ramseyMidpoint10Paths3_checked

private def ramseyMidpoint10Join2 := ramseyMidpoint10Join0 ++ ramseyMidpoint10Join1
private theorem ramseyMidpoint10Join2_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) (344831/12800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint10Join2 = true := ramseyCellCheck_append ramseyMidpoint10Join0_checked ramseyMidpoint10Join1_checked

private def ramseyMidpoint10Join3 := ramseyMidpoint10Join2 ++ ramseyMidpoint10Paths4
private theorem ramseyMidpoint10Join3_checked :
    ramseyCellCheck 33 (653/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint10Join3 = true := ramseyCellCheck_append ramseyMidpoint10Join2_checked ramseyMidpoint10Paths4_checked

private theorem ramseyMidpoint10 : ramseyMaxGap 33 22 (653/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint10Join3_checked
  have h := ramseyBound_of_numericCover 33 (653/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab10 :
    ∀ u ∈ Set.Icc ((323/800) : ℝ) (33/80), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (323/800) (33/80)
  convert ramseyMidpoint10 using 1 <;> norm_num
