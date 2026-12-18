module

public import Windows

@[expose] public section

namespace GoldbachCertificates

set_option maxHeartbeats 6000000 in
private theorem table0 (n : ℕ) (he : Even n) (hl : 201 ≤ n) (hu : n ≤ 300) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := he
  by_cases h252 : n < 252
  · by_cases h226 : n < 226
    · by_cases h214 : n < 214
      · by_cases h208 : n < 208
        · by_cases h204 : n < 204
          · exact ⟨3, 199, by norm_num, by norm_num, by omega⟩
          · by_cases h206 : n < 206
            · exact ⟨5, 199, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 199, by norm_num, by norm_num, by omega⟩
        · by_cases h210 : n < 210
          · exact ⟨11, 197, by norm_num, by norm_num, by omega⟩
          · by_cases h212 : n < 212
            · exact ⟨11, 199, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 199, by norm_num, by norm_num, by omega⟩
      · by_cases h220 : n < 220
        · by_cases h216 : n < 216
          · exact ⟨3, 211, by norm_num, by norm_num, by omega⟩
          · by_cases h218 : n < 218
            · exact ⟨5, 211, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 211, by norm_num, by norm_num, by omega⟩
        · by_cases h222 : n < 222
          · exact ⟨23, 197, by norm_num, by norm_num, by omega⟩
          · by_cases h224 : n < 224
            · exact ⟨11, 211, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 211, by norm_num, by norm_num, by omega⟩
    · by_cases h238 : n < 238
      · by_cases h232 : n < 232
        · by_cases h228 : n < 228
          · exact ⟨3, 223, by norm_num, by norm_num, by omega⟩
          · by_cases h230 : n < 230
            · exact ⟨5, 223, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 227, by norm_num, by norm_num, by omega⟩
        · by_cases h234 : n < 234
          · exact ⟨3, 229, by norm_num, by norm_num, by omega⟩
          · by_cases h236 : n < 236
            · exact ⟨5, 229, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 233, by norm_num, by norm_num, by omega⟩
      · by_cases h244 : n < 244
        · by_cases h240 : n < 240
          · exact ⟨5, 233, by norm_num, by norm_num, by omega⟩
          · by_cases h242 : n < 242
            · exact ⟨7, 233, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 239, by norm_num, by norm_num, by omega⟩
        · by_cases h248 : n < 248
          · by_cases h246 : n < 246
            · exact ⟨3, 241, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 241, by norm_num, by norm_num, by omega⟩
          · by_cases h250 : n < 250
            · exact ⟨7, 241, by norm_num, by norm_num, by omega⟩
            · exact ⟨11, 239, by norm_num, by norm_num, by omega⟩
  · by_cases h276 : n < 276
    · by_cases h264 : n < 264
      · by_cases h258 : n < 258
        · by_cases h254 : n < 254
          · exact ⟨11, 241, by norm_num, by norm_num, by omega⟩
          · by_cases h256 : n < 256
            · exact ⟨3, 251, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 251, by norm_num, by norm_num, by omega⟩
        · by_cases h260 : n < 260
          · exact ⟨7, 251, by norm_num, by norm_num, by omega⟩
          · by_cases h262 : n < 262
            · exact ⟨3, 257, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 257, by norm_num, by norm_num, by omega⟩
      · by_cases h270 : n < 270
        · by_cases h266 : n < 266
          · exact ⟨7, 257, by norm_num, by norm_num, by omega⟩
          · by_cases h268 : n < 268
            · exact ⟨3, 263, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 263, by norm_num, by norm_num, by omega⟩
        · by_cases h272 : n < 272
          · exact ⟨7, 263, by norm_num, by norm_num, by omega⟩
          · by_cases h274 : n < 274
            · exact ⟨3, 269, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 271, by norm_num, by norm_num, by omega⟩
    · by_cases h288 : n < 288
      · by_cases h282 : n < 282
        · by_cases h278 : n < 278
          · exact ⟨5, 271, by norm_num, by norm_num, by omega⟩
          · by_cases h280 : n < 280
            · exact ⟨7, 271, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 277, by norm_num, by norm_num, by omega⟩
        · by_cases h284 : n < 284
          · exact ⟨5, 277, by norm_num, by norm_num, by omega⟩
          · by_cases h286 : n < 286
            · exact ⟨3, 281, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 283, by norm_num, by norm_num, by omega⟩
      · by_cases h294 : n < 294
        · by_cases h290 : n < 290
          · exact ⟨5, 283, by norm_num, by norm_num, by omega⟩
          · by_cases h292 : n < 292
            · exact ⟨7, 283, by norm_num, by norm_num, by omega⟩
            · exact ⟨11, 281, by norm_num, by norm_num, by omega⟩
        · by_cases h298 : n < 298
          · by_cases h296 : n < 296
            · exact ⟨11, 283, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 293, by norm_num, by norm_num, by omega⟩
          · by_cases h300 : n < 300
            · exact ⟨5, 293, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 293, by norm_num, by norm_num, by omega⟩

set_option maxHeartbeats 6000000 in
private theorem table1 (n : ℕ) (he : Even n) (hl : 301 ≤ n) (hu : n ≤ 400) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := he
  by_cases h352 : n < 352
  · by_cases h326 : n < 326
    · by_cases h314 : n < 314
      · by_cases h308 : n < 308
        · by_cases h304 : n < 304
          · exact ⟨19, 283, by norm_num, by norm_num, by omega⟩
          · by_cases h306 : n < 306
            · exact ⟨11, 293, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 293, by norm_num, by norm_num, by omega⟩
        · by_cases h310 : n < 310
          · exact ⟨31, 277, by norm_num, by norm_num, by omega⟩
          · by_cases h312 : n < 312
            · exact ⟨3, 307, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 307, by norm_num, by norm_num, by omega⟩
      · by_cases h320 : n < 320
        · by_cases h316 : n < 316
          · exact ⟨3, 311, by norm_num, by norm_num, by omega⟩
          · by_cases h318 : n < 318
            · exact ⟨3, 313, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 313, by norm_num, by norm_num, by omega⟩
        · by_cases h322 : n < 322
          · exact ⟨3, 317, by norm_num, by norm_num, by omega⟩
          · by_cases h324 : n < 324
            · exact ⟨5, 317, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 317, by norm_num, by norm_num, by omega⟩
    · by_cases h338 : n < 338
      · by_cases h332 : n < 332
        · by_cases h328 : n < 328
          · exact ⟨13, 313, by norm_num, by norm_num, by omega⟩
          · by_cases h330 : n < 330
            · exact ⟨11, 317, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 317, by norm_num, by norm_num, by omega⟩
        · by_cases h334 : n < 334
          · exact ⟨19, 313, by norm_num, by norm_num, by omega⟩
          · by_cases h336 : n < 336
            · exact ⟨3, 331, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 331, by norm_num, by norm_num, by omega⟩
      · by_cases h344 : n < 344
        · by_cases h340 : n < 340
          · exact ⟨7, 331, by norm_num, by norm_num, by omega⟩
          · by_cases h342 : n < 342
            · exact ⟨3, 337, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 337, by norm_num, by norm_num, by omega⟩
        · by_cases h348 : n < 348
          · by_cases h346 : n < 346
            · exact ⟨7, 337, by norm_num, by norm_num, by omega⟩
            · exact ⟨29, 317, by norm_num, by norm_num, by omega⟩
          · by_cases h350 : n < 350
            · exact ⟨11, 337, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 347, by norm_num, by norm_num, by omega⟩
  · by_cases h376 : n < 376
    · by_cases h364 : n < 364
      · by_cases h358 : n < 358
        · by_cases h354 : n < 354
          · exact ⟨3, 349, by norm_num, by norm_num, by omega⟩
          · by_cases h356 : n < 356
            · exact ⟨5, 349, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 353, by norm_num, by norm_num, by omega⟩
        · by_cases h360 : n < 360
          · exact ⟨5, 353, by norm_num, by norm_num, by omega⟩
          · by_cases h362 : n < 362
            · exact ⟨7, 353, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 359, by norm_num, by norm_num, by omega⟩
      · by_cases h370 : n < 370
        · by_cases h366 : n < 366
          · exact ⟨5, 359, by norm_num, by norm_num, by omega⟩
          · by_cases h368 : n < 368
            · exact ⟨7, 359, by norm_num, by norm_num, by omega⟩
            · exact ⟨19, 349, by norm_num, by norm_num, by omega⟩
        · by_cases h372 : n < 372
          · exact ⟨3, 367, by norm_num, by norm_num, by omega⟩
          · by_cases h374 : n < 374
            · exact ⟨5, 367, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 367, by norm_num, by norm_num, by omega⟩
    · by_cases h388 : n < 388
      · by_cases h382 : n < 382
        · by_cases h378 : n < 378
          · exact ⟨3, 373, by norm_num, by norm_num, by omega⟩
          · by_cases h380 : n < 380
            · exact ⟨5, 373, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 373, by norm_num, by norm_num, by omega⟩
        · by_cases h384 : n < 384
          · exact ⟨3, 379, by norm_num, by norm_num, by omega⟩
          · by_cases h386 : n < 386
            · exact ⟨5, 379, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 383, by norm_num, by norm_num, by omega⟩
      · by_cases h394 : n < 394
        · by_cases h390 : n < 390
          · exact ⟨5, 383, by norm_num, by norm_num, by omega⟩
          · by_cases h392 : n < 392
            · exact ⟨7, 383, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 389, by norm_num, by norm_num, by omega⟩
        · by_cases h398 : n < 398
          · by_cases h396 : n < 396
            · exact ⟨5, 389, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 389, by norm_num, by norm_num, by omega⟩
          · by_cases h400 : n < 400
            · exact ⟨19, 379, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 397, by norm_num, by norm_num, by omega⟩

set_option maxHeartbeats 6000000 in
private theorem table2 (n : ℕ) (he : Even n) (hl : 401 ≤ n) (hu : n ≤ 500) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := he
  by_cases h452 : n < 452
  · by_cases h426 : n < 426
    · by_cases h414 : n < 414
      · by_cases h408 : n < 408
        · by_cases h404 : n < 404
          · exact ⟨5, 397, by norm_num, by norm_num, by omega⟩
          · by_cases h406 : n < 406
            · exact ⟨3, 401, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 401, by norm_num, by norm_num, by omega⟩
        · by_cases h410 : n < 410
          · exact ⟨7, 401, by norm_num, by norm_num, by omega⟩
          · by_cases h412 : n < 412
            · exact ⟨13, 397, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 409, by norm_num, by norm_num, by omega⟩
      · by_cases h420 : n < 420
        · by_cases h416 : n < 416
          · exact ⟨5, 409, by norm_num, by norm_num, by omega⟩
          · by_cases h418 : n < 418
            · exact ⟨7, 409, by norm_num, by norm_num, by omega⟩
            · exact ⟨17, 401, by norm_num, by norm_num, by omega⟩
        · by_cases h422 : n < 422
          · exact ⟨11, 409, by norm_num, by norm_num, by omega⟩
          · by_cases h424 : n < 424
            · exact ⟨3, 419, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 421, by norm_num, by norm_num, by omega⟩
    · by_cases h438 : n < 438
      · by_cases h432 : n < 432
        · by_cases h428 : n < 428
          · exact ⟨5, 421, by norm_num, by norm_num, by omega⟩
          · by_cases h430 : n < 430
            · exact ⟨7, 421, by norm_num, by norm_num, by omega⟩
            · exact ⟨11, 419, by norm_num, by norm_num, by omega⟩
        · by_cases h434 : n < 434
          · exact ⟨11, 421, by norm_num, by norm_num, by omega⟩
          · by_cases h436 : n < 436
            · exact ⟨3, 431, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 433, by norm_num, by norm_num, by omega⟩
      · by_cases h444 : n < 444
        · by_cases h440 : n < 440
          · exact ⟨5, 433, by norm_num, by norm_num, by omega⟩
          · by_cases h442 : n < 442
            · exact ⟨7, 433, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 439, by norm_num, by norm_num, by omega⟩
        · by_cases h448 : n < 448
          · by_cases h446 : n < 446
            · exact ⟨5, 439, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 443, by norm_num, by norm_num, by omega⟩
          · by_cases h450 : n < 450
            · exact ⟨5, 443, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 443, by norm_num, by norm_num, by omega⟩
  · by_cases h476 : n < 476
    · by_cases h464 : n < 464
      · by_cases h458 : n < 458
        · by_cases h454 : n < 454
          · exact ⟨3, 449, by norm_num, by norm_num, by omega⟩
          · by_cases h456 : n < 456
            · exact ⟨5, 449, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 449, by norm_num, by norm_num, by omega⟩
        · by_cases h460 : n < 460
          · exact ⟨19, 439, by norm_num, by norm_num, by omega⟩
          · by_cases h462 : n < 462
            · exact ⟨3, 457, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 457, by norm_num, by norm_num, by omega⟩
      · by_cases h470 : n < 470
        · by_cases h466 : n < 466
          · exact ⟨3, 461, by norm_num, by norm_num, by omega⟩
          · by_cases h468 : n < 468
            · exact ⟨3, 463, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 463, by norm_num, by norm_num, by omega⟩
        · by_cases h472 : n < 472
          · exact ⟨3, 467, by norm_num, by norm_num, by omega⟩
          · by_cases h474 : n < 474
            · exact ⟨5, 467, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 467, by norm_num, by norm_num, by omega⟩
    · by_cases h488 : n < 488
      · by_cases h482 : n < 482
        · by_cases h478 : n < 478
          · exact ⟨13, 463, by norm_num, by norm_num, by omega⟩
          · by_cases h480 : n < 480
            · exact ⟨11, 467, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 467, by norm_num, by norm_num, by omega⟩
        · by_cases h484 : n < 484
          · exact ⟨3, 479, by norm_num, by norm_num, by omega⟩
          · by_cases h486 : n < 486
            · exact ⟨5, 479, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 479, by norm_num, by norm_num, by omega⟩
      · by_cases h494 : n < 494
        · by_cases h490 : n < 490
          · exact ⟨31, 457, by norm_num, by norm_num, by omega⟩
          · by_cases h492 : n < 492
            · exact ⟨3, 487, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 487, by norm_num, by norm_num, by omega⟩
        · by_cases h498 : n < 498
          · by_cases h496 : n < 496
            · exact ⟨3, 491, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 491, by norm_num, by norm_num, by omega⟩
          · by_cases h500 : n < 500
            · exact ⟨7, 491, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 487, by norm_num, by norm_num, by omega⟩

set_option maxHeartbeats 6000000 in
private theorem table3 (n : ℕ) (he : Even n) (hl : 501 ≤ n) (hu : n ≤ 600) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := he
  by_cases h552 : n < 552
  · by_cases h526 : n < 526
    · by_cases h514 : n < 514
      · by_cases h508 : n < 508
        · by_cases h504 : n < 504
          · exact ⟨3, 499, by norm_num, by norm_num, by omega⟩
          · by_cases h506 : n < 506
            · exact ⟨5, 499, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 503, by norm_num, by norm_num, by omega⟩
        · by_cases h510 : n < 510
          · exact ⟨5, 503, by norm_num, by norm_num, by omega⟩
          · by_cases h512 : n < 512
            · exact ⟨7, 503, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 509, by norm_num, by norm_num, by omega⟩
      · by_cases h520 : n < 520
        · by_cases h516 : n < 516
          · exact ⟨5, 509, by norm_num, by norm_num, by omega⟩
          · by_cases h518 : n < 518
            · exact ⟨7, 509, by norm_num, by norm_num, by omega⟩
            · exact ⟨19, 499, by norm_num, by norm_num, by omega⟩
        · by_cases h522 : n < 522
          · exact ⟨11, 509, by norm_num, by norm_num, by omega⟩
          · by_cases h524 : n < 524
            · exact ⟨13, 509, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 521, by norm_num, by norm_num, by omega⟩
    · by_cases h538 : n < 538
      · by_cases h532 : n < 532
        · by_cases h528 : n < 528
          · exact ⟨3, 523, by norm_num, by norm_num, by omega⟩
          · by_cases h530 : n < 530
            · exact ⟨5, 523, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 523, by norm_num, by norm_num, by omega⟩
        · by_cases h534 : n < 534
          · exact ⟨11, 521, by norm_num, by norm_num, by omega⟩
          · by_cases h536 : n < 536
            · exact ⟨11, 523, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 523, by norm_num, by norm_num, by omega⟩
      · by_cases h544 : n < 544
        · by_cases h540 : n < 540
          · exact ⟨17, 521, by norm_num, by norm_num, by omega⟩
          · by_cases h542 : n < 542
            · exact ⟨17, 523, by norm_num, by norm_num, by omega⟩
            · exact ⟨19, 523, by norm_num, by norm_num, by omega⟩
        · by_cases h548 : n < 548
          · by_cases h546 : n < 546
            · exact ⟨3, 541, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 541, by norm_num, by norm_num, by omega⟩
          · by_cases h550 : n < 550
            · exact ⟨7, 541, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 547, by norm_num, by norm_num, by omega⟩
  · by_cases h576 : n < 576
    · by_cases h564 : n < 564
      · by_cases h558 : n < 558
        · by_cases h554 : n < 554
          · exact ⟨5, 547, by norm_num, by norm_num, by omega⟩
          · by_cases h556 : n < 556
            · exact ⟨7, 547, by norm_num, by norm_num, by omega⟩
            · exact ⟨47, 509, by norm_num, by norm_num, by omega⟩
        · by_cases h560 : n < 560
          · exact ⟨11, 547, by norm_num, by norm_num, by omega⟩
          · by_cases h562 : n < 562
            · exact ⟨3, 557, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 557, by norm_num, by norm_num, by omega⟩
      · by_cases h570 : n < 570
        · by_cases h566 : n < 566
          · exact ⟨7, 557, by norm_num, by norm_num, by omega⟩
          · by_cases h568 : n < 568
            · exact ⟨3, 563, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 563, by norm_num, by norm_num, by omega⟩
        · by_cases h572 : n < 572
          · exact ⟨7, 563, by norm_num, by norm_num, by omega⟩
          · by_cases h574 : n < 574
            · exact ⟨3, 569, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 571, by norm_num, by norm_num, by omega⟩
    · by_cases h588 : n < 588
      · by_cases h582 : n < 582
        · by_cases h578 : n < 578
          · exact ⟨5, 571, by norm_num, by norm_num, by omega⟩
          · by_cases h580 : n < 580
            · exact ⟨7, 571, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 577, by norm_num, by norm_num, by omega⟩
        · by_cases h584 : n < 584
          · exact ⟨5, 577, by norm_num, by norm_num, by omega⟩
          · by_cases h586 : n < 586
            · exact ⟨7, 577, by norm_num, by norm_num, by omega⟩
            · exact ⟨17, 569, by norm_num, by norm_num, by omega⟩
      · by_cases h594 : n < 594
        · by_cases h590 : n < 590
          · exact ⟨11, 577, by norm_num, by norm_num, by omega⟩
          · by_cases h592 : n < 592
            · exact ⟨3, 587, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 587, by norm_num, by norm_num, by omega⟩
        · by_cases h598 : n < 598
          · by_cases h596 : n < 596
            · exact ⟨7, 587, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 593, by norm_num, by norm_num, by omega⟩
          · by_cases h600 : n < 600
            · exact ⟨5, 593, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 593, by norm_num, by norm_num, by omega⟩

set_option maxHeartbeats 6000000 in
private theorem table4 (n : ℕ) (he : Even n) (hl : 601 ≤ n) (hu : n ≤ 700) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := he
  by_cases h652 : n < 652
  · by_cases h626 : n < 626
    · by_cases h614 : n < 614
      · by_cases h608 : n < 608
        · by_cases h604 : n < 604
          · exact ⟨3, 599, by norm_num, by norm_num, by omega⟩
          · by_cases h606 : n < 606
            · exact ⟨3, 601, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 601, by norm_num, by norm_num, by omega⟩
        · by_cases h610 : n < 610
          · exact ⟨7, 601, by norm_num, by norm_num, by omega⟩
          · by_cases h612 : n < 612
            · exact ⟨3, 607, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 607, by norm_num, by norm_num, by omega⟩
      · by_cases h620 : n < 620
        · by_cases h616 : n < 616
          · exact ⟨7, 607, by norm_num, by norm_num, by omega⟩
          · by_cases h618 : n < 618
            · exact ⟨3, 613, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 613, by norm_num, by norm_num, by omega⟩
        · by_cases h622 : n < 622
          · exact ⟨3, 617, by norm_num, by norm_num, by omega⟩
          · by_cases h624 : n < 624
            · exact ⟨3, 619, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 619, by norm_num, by norm_num, by omega⟩
    · by_cases h638 : n < 638
      · by_cases h632 : n < 632
        · by_cases h628 : n < 628
          · exact ⟨7, 619, by norm_num, by norm_num, by omega⟩
          · by_cases h630 : n < 630
            · exact ⟨11, 617, by norm_num, by norm_num, by omega⟩
            · exact ⟨11, 619, by norm_num, by norm_num, by omega⟩
        · by_cases h634 : n < 634
          · exact ⟨13, 619, by norm_num, by norm_num, by omega⟩
          · by_cases h636 : n < 636
            · exact ⟨3, 631, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 631, by norm_num, by norm_num, by omega⟩
      · by_cases h644 : n < 644
        · by_cases h640 : n < 640
          · exact ⟨7, 631, by norm_num, by norm_num, by omega⟩
          · by_cases h642 : n < 642
            · exact ⟨23, 617, by norm_num, by norm_num, by omega⟩
            · exact ⟨11, 631, by norm_num, by norm_num, by omega⟩
        · by_cases h648 : n < 648
          · by_cases h646 : n < 646
            · exact ⟨3, 641, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 643, by norm_num, by norm_num, by omega⟩
          · by_cases h650 : n < 650
            · exact ⟨5, 643, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 647, by norm_num, by norm_num, by omega⟩
  · by_cases h676 : n < 676
    · by_cases h664 : n < 664
      · by_cases h658 : n < 658
        · by_cases h654 : n < 654
          · exact ⟨5, 647, by norm_num, by norm_num, by omega⟩
          · by_cases h656 : n < 656
            · exact ⟨7, 647, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 653, by norm_num, by norm_num, by omega⟩
        · by_cases h660 : n < 660
          · exact ⟨5, 653, by norm_num, by norm_num, by omega⟩
          · by_cases h662 : n < 662
            · exact ⟨7, 653, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 659, by norm_num, by norm_num, by omega⟩
      · by_cases h670 : n < 670
        · by_cases h666 : n < 666
          · exact ⟨3, 661, by norm_num, by norm_num, by omega⟩
          · by_cases h668 : n < 668
            · exact ⟨5, 661, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 661, by norm_num, by norm_num, by omega⟩
        · by_cases h672 : n < 672
          · exact ⟨11, 659, by norm_num, by norm_num, by omega⟩
          · by_cases h674 : n < 674
            · exact ⟨11, 661, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 661, by norm_num, by norm_num, by omega⟩
    · by_cases h688 : n < 688
      · by_cases h682 : n < 682
        · by_cases h678 : n < 678
          · exact ⟨3, 673, by norm_num, by norm_num, by omega⟩
          · by_cases h680 : n < 680
            · exact ⟨5, 673, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 677, by norm_num, by norm_num, by omega⟩
        · by_cases h684 : n < 684
          · exact ⟨5, 677, by norm_num, by norm_num, by omega⟩
          · by_cases h686 : n < 686
            · exact ⟨7, 677, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 683, by norm_num, by norm_num, by omega⟩
      · by_cases h694 : n < 694
        · by_cases h690 : n < 690
          · exact ⟨5, 683, by norm_num, by norm_num, by omega⟩
          · by_cases h692 : n < 692
            · exact ⟨7, 683, by norm_num, by norm_num, by omega⟩
            · exact ⟨19, 673, by norm_num, by norm_num, by omega⟩
        · by_cases h698 : n < 698
          · by_cases h696 : n < 696
            · exact ⟨3, 691, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 691, by norm_num, by norm_num, by omega⟩
          · by_cases h700 : n < 700
            · exact ⟨7, 691, by norm_num, by norm_num, by omega⟩
            · exact ⟨17, 683, by norm_num, by norm_num, by omega⟩

set_option maxHeartbeats 6000000 in
private theorem table5 (n : ℕ) (he : Even n) (hl : 701 ≤ n) (hu : n ≤ 800) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := he
  by_cases h752 : n < 752
  · by_cases h726 : n < 726
    · by_cases h714 : n < 714
      · by_cases h708 : n < 708
        · by_cases h704 : n < 704
          · exact ⟨11, 691, by norm_num, by norm_num, by omega⟩
          · by_cases h706 : n < 706
            · exact ⟨3, 701, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 701, by norm_num, by norm_num, by omega⟩
        · by_cases h710 : n < 710
          · exact ⟨7, 701, by norm_num, by norm_num, by omega⟩
          · by_cases h712 : n < 712
            · exact ⟨19, 691, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 709, by norm_num, by norm_num, by omega⟩
      · by_cases h720 : n < 720
        · by_cases h716 : n < 716
          · exact ⟨5, 709, by norm_num, by norm_num, by omega⟩
          · by_cases h718 : n < 718
            · exact ⟨7, 709, by norm_num, by norm_num, by omega⟩
            · exact ⟨17, 701, by norm_num, by norm_num, by omega⟩
        · by_cases h722 : n < 722
          · exact ⟨11, 709, by norm_num, by norm_num, by omega⟩
          · by_cases h724 : n < 724
            · exact ⟨3, 719, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 719, by norm_num, by norm_num, by omega⟩
    · by_cases h738 : n < 738
      · by_cases h732 : n < 732
        · by_cases h728 : n < 728
          · exact ⟨7, 719, by norm_num, by norm_num, by omega⟩
          · by_cases h730 : n < 730
            · exact ⟨19, 709, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 727, by norm_num, by norm_num, by omega⟩
        · by_cases h734 : n < 734
          · exact ⟨5, 727, by norm_num, by norm_num, by omega⟩
          · by_cases h736 : n < 736
            · exact ⟨7, 727, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 733, by norm_num, by norm_num, by omega⟩
      · by_cases h744 : n < 744
        · by_cases h740 : n < 740
          · exact ⟨5, 733, by norm_num, by norm_num, by omega⟩
          · by_cases h742 : n < 742
            · exact ⟨7, 733, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 739, by norm_num, by norm_num, by omega⟩
        · by_cases h748 : n < 748
          · by_cases h746 : n < 746
            · exact ⟨5, 739, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 743, by norm_num, by norm_num, by omega⟩
          · by_cases h750 : n < 750
            · exact ⟨5, 743, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 743, by norm_num, by norm_num, by omega⟩
  · by_cases h776 : n < 776
    · by_cases h764 : n < 764
      · by_cases h758 : n < 758
        · by_cases h754 : n < 754
          · exact ⟨13, 739, by norm_num, by norm_num, by omega⟩
          · by_cases h756 : n < 756
            · exact ⟨3, 751, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 751, by norm_num, by norm_num, by omega⟩
        · by_cases h760 : n < 760
          · exact ⟨7, 751, by norm_num, by norm_num, by omega⟩
          · by_cases h762 : n < 762
            · exact ⟨3, 757, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 757, by norm_num, by norm_num, by omega⟩
      · by_cases h770 : n < 770
        · by_cases h766 : n < 766
          · exact ⟨3, 761, by norm_num, by norm_num, by omega⟩
          · by_cases h768 : n < 768
            · exact ⟨5, 761, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 761, by norm_num, by norm_num, by omega⟩
        · by_cases h772 : n < 772
          · exact ⟨13, 757, by norm_num, by norm_num, by omega⟩
          · by_cases h774 : n < 774
            · exact ⟨3, 769, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 769, by norm_num, by norm_num, by omega⟩
    · by_cases h788 : n < 788
      · by_cases h782 : n < 782
        · by_cases h778 : n < 778
          · exact ⟨3, 773, by norm_num, by norm_num, by omega⟩
          · by_cases h780 : n < 780
            · exact ⟨5, 773, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 773, by norm_num, by norm_num, by omega⟩
        · by_cases h784 : n < 784
          · exact ⟨13, 769, by norm_num, by norm_num, by omega⟩
          · by_cases h786 : n < 786
            · exact ⟨11, 773, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 773, by norm_num, by norm_num, by omega⟩
      · by_cases h794 : n < 794
        · by_cases h790 : n < 790
          · exact ⟨19, 769, by norm_num, by norm_num, by omega⟩
          · by_cases h792 : n < 792
            · exact ⟨3, 787, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 787, by norm_num, by norm_num, by omega⟩
        · by_cases h798 : n < 798
          · by_cases h796 : n < 796
            · exact ⟨7, 787, by norm_num, by norm_num, by omega⟩
            · exact ⟨23, 773, by norm_num, by norm_num, by omega⟩
          · by_cases h800 : n < 800
            · exact ⟨11, 787, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 797, by norm_num, by norm_num, by omega⟩

set_option maxHeartbeats 6000000 in
private theorem table6 (n : ℕ) (he : Even n) (hl : 801 ≤ n) (hu : n ≤ 900) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := he
  by_cases h852 : n < 852
  · by_cases h826 : n < 826
    · by_cases h814 : n < 814
      · by_cases h808 : n < 808
        · by_cases h804 : n < 804
          · exact ⟨5, 797, by norm_num, by norm_num, by omega⟩
          · by_cases h806 : n < 806
            · exact ⟨7, 797, by norm_num, by norm_num, by omega⟩
            · exact ⟨19, 787, by norm_num, by norm_num, by omega⟩
        · by_cases h810 : n < 810
          · exact ⟨11, 797, by norm_num, by norm_num, by omega⟩
          · by_cases h812 : n < 812
            · exact ⟨13, 797, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 809, by norm_num, by norm_num, by omega⟩
      · by_cases h820 : n < 820
        · by_cases h816 : n < 816
          · exact ⟨3, 811, by norm_num, by norm_num, by omega⟩
          · by_cases h818 : n < 818
            · exact ⟨5, 811, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 811, by norm_num, by norm_num, by omega⟩
        · by_cases h822 : n < 822
          · exact ⟨11, 809, by norm_num, by norm_num, by omega⟩
          · by_cases h824 : n < 824
            · exact ⟨11, 811, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 821, by norm_num, by norm_num, by omega⟩
    · by_cases h838 : n < 838
      · by_cases h832 : n < 832
        · by_cases h828 : n < 828
          · exact ⟨3, 823, by norm_num, by norm_num, by omega⟩
          · by_cases h830 : n < 830
            · exact ⟨5, 823, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 827, by norm_num, by norm_num, by omega⟩
        · by_cases h834 : n < 834
          · exact ⟨3, 829, by norm_num, by norm_num, by omega⟩
          · by_cases h836 : n < 836
            · exact ⟨5, 829, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 829, by norm_num, by norm_num, by omega⟩
      · by_cases h844 : n < 844
        · by_cases h840 : n < 840
          · exact ⟨11, 827, by norm_num, by norm_num, by omega⟩
          · by_cases h842 : n < 842
            · exact ⟨11, 829, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 839, by norm_num, by norm_num, by omega⟩
        · by_cases h848 : n < 848
          · by_cases h846 : n < 846
            · exact ⟨5, 839, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 839, by norm_num, by norm_num, by omega⟩
          · by_cases h850 : n < 850
            · exact ⟨19, 829, by norm_num, by norm_num, by omega⟩
            · exact ⟨11, 839, by norm_num, by norm_num, by omega⟩
  · by_cases h876 : n < 876
    · by_cases h864 : n < 864
      · by_cases h858 : n < 858
        · by_cases h854 : n < 854
          · exact ⟨13, 839, by norm_num, by norm_num, by omega⟩
          · by_cases h856 : n < 856
            · exact ⟨31, 823, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 853, by norm_num, by norm_num, by omega⟩
        · by_cases h860 : n < 860
          · exact ⟨5, 853, by norm_num, by norm_num, by omega⟩
          · by_cases h862 : n < 862
            · exact ⟨3, 857, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 859, by norm_num, by norm_num, by omega⟩
      · by_cases h870 : n < 870
        · by_cases h866 : n < 866
          · exact ⟨5, 859, by norm_num, by norm_num, by omega⟩
          · by_cases h868 : n < 868
            · exact ⟨3, 863, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 863, by norm_num, by norm_num, by omega⟩
        · by_cases h872 : n < 872
          · exact ⟨7, 863, by norm_num, by norm_num, by omega⟩
          · by_cases h874 : n < 874
            · exact ⟨13, 859, by norm_num, by norm_num, by omega⟩
            · exact ⟨11, 863, by norm_num, by norm_num, by omega⟩
    · by_cases h888 : n < 888
      · by_cases h882 : n < 882
        · by_cases h878 : n < 878
          · exact ⟨13, 863, by norm_num, by norm_num, by omega⟩
          · by_cases h880 : n < 880
            · exact ⟨19, 859, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 877, by norm_num, by norm_num, by omega⟩
        · by_cases h884 : n < 884
          · exact ⟨5, 877, by norm_num, by norm_num, by omega⟩
          · by_cases h886 : n < 886
            · exact ⟨3, 881, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 883, by norm_num, by norm_num, by omega⟩
      · by_cases h894 : n < 894
        · by_cases h890 : n < 890
          · exact ⟨5, 883, by norm_num, by norm_num, by omega⟩
          · by_cases h892 : n < 892
            · exact ⟨3, 887, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 887, by norm_num, by norm_num, by omega⟩
        · by_cases h898 : n < 898
          · by_cases h896 : n < 896
            · exact ⟨7, 887, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 883, by norm_num, by norm_num, by omega⟩
          · by_cases h900 : n < 900
            · exact ⟨11, 887, by norm_num, by norm_num, by omega⟩
            · exact ⟨13, 887, by norm_num, by norm_num, by omega⟩

set_option maxHeartbeats 6000000 in
private theorem table7 (n : ℕ) (he : Even n) (hl : 901 ≤ n) (hu : n ≤ 1000) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := he
  by_cases h952 : n < 952
  · by_cases h926 : n < 926
    · by_cases h914 : n < 914
      · by_cases h908 : n < 908
        · by_cases h904 : n < 904
          · exact ⟨19, 883, by norm_num, by norm_num, by omega⟩
          · by_cases h906 : n < 906
            · exact ⟨17, 887, by norm_num, by norm_num, by omega⟩
            · exact ⟨19, 887, by norm_num, by norm_num, by omega⟩
        · by_cases h910 : n < 910
          · exact ⟨31, 877, by norm_num, by norm_num, by omega⟩
          · by_cases h912 : n < 912
            · exact ⟨3, 907, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 907, by norm_num, by norm_num, by omega⟩
      · by_cases h920 : n < 920
        · by_cases h916 : n < 916
          · exact ⟨3, 911, by norm_num, by norm_num, by omega⟩
          · by_cases h918 : n < 918
            · exact ⟨5, 911, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 911, by norm_num, by norm_num, by omega⟩
        · by_cases h922 : n < 922
          · exact ⟨13, 907, by norm_num, by norm_num, by omega⟩
          · by_cases h924 : n < 924
            · exact ⟨3, 919, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 919, by norm_num, by norm_num, by omega⟩
    · by_cases h938 : n < 938
      · by_cases h932 : n < 932
        · by_cases h928 : n < 928
          · exact ⟨7, 919, by norm_num, by norm_num, by omega⟩
          · by_cases h930 : n < 930
            · exact ⟨17, 911, by norm_num, by norm_num, by omega⟩
            · exact ⟨11, 919, by norm_num, by norm_num, by omega⟩
        · by_cases h934 : n < 934
          · exact ⟨3, 929, by norm_num, by norm_num, by omega⟩
          · by_cases h936 : n < 936
            · exact ⟨5, 929, by norm_num, by norm_num, by omega⟩
            · exact ⟨7, 929, by norm_num, by norm_num, by omega⟩
      · by_cases h944 : n < 944
        · by_cases h940 : n < 940
          · exact ⟨19, 919, by norm_num, by norm_num, by omega⟩
          · by_cases h942 : n < 942
            · exact ⟨3, 937, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 937, by norm_num, by norm_num, by omega⟩
        · by_cases h948 : n < 948
          · by_cases h946 : n < 946
            · exact ⟨3, 941, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 941, by norm_num, by norm_num, by omega⟩
          · by_cases h950 : n < 950
            · exact ⟨7, 941, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 947, by norm_num, by norm_num, by omega⟩
  · by_cases h976 : n < 976
    · by_cases h964 : n < 964
      · by_cases h958 : n < 958
        · by_cases h954 : n < 954
          · exact ⟨5, 947, by norm_num, by norm_num, by omega⟩
          · by_cases h956 : n < 956
            · exact ⟨7, 947, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 953, by norm_num, by norm_num, by omega⟩
        · by_cases h960 : n < 960
          · exact ⟨5, 953, by norm_num, by norm_num, by omega⟩
          · by_cases h962 : n < 962
            · exact ⟨7, 953, by norm_num, by norm_num, by omega⟩
            · exact ⟨43, 919, by norm_num, by norm_num, by omega⟩
      · by_cases h970 : n < 970
        · by_cases h966 : n < 966
          · exact ⟨11, 953, by norm_num, by norm_num, by omega⟩
          · by_cases h968 : n < 968
            · exact ⟨13, 953, by norm_num, by norm_num, by omega⟩
            · exact ⟨31, 937, by norm_num, by norm_num, by omega⟩
        · by_cases h972 : n < 972
          · exact ⟨3, 967, by norm_num, by norm_num, by omega⟩
          · by_cases h974 : n < 974
            · exact ⟨5, 967, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 971, by norm_num, by norm_num, by omega⟩
    · by_cases h988 : n < 988
      · by_cases h982 : n < 982
        · by_cases h978 : n < 978
          · exact ⟨5, 971, by norm_num, by norm_num, by omega⟩
          · by_cases h980 : n < 980
            · exact ⟨7, 971, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 977, by norm_num, by norm_num, by omega⟩
        · by_cases h984 : n < 984
          · exact ⟨5, 977, by norm_num, by norm_num, by omega⟩
          · by_cases h986 : n < 986
            · exact ⟨7, 977, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 983, by norm_num, by norm_num, by omega⟩
      · by_cases h994 : n < 994
        · by_cases h990 : n < 990
          · exact ⟨5, 983, by norm_num, by norm_num, by omega⟩
          · by_cases h992 : n < 992
            · exact ⟨7, 983, by norm_num, by norm_num, by omega⟩
            · exact ⟨73, 919, by norm_num, by norm_num, by omega⟩
        · by_cases h998 : n < 998
          · by_cases h996 : n < 996
            · exact ⟨3, 991, by norm_num, by norm_num, by omega⟩
            · exact ⟨5, 991, by norm_num, by norm_num, by omega⟩
          · by_cases h1000 : n < 1000
            · exact ⟨7, 991, by norm_num, by norm_num, by omega⟩
            · exact ⟨3, 997, by norm_num, by norm_num, by omega⟩

theorem binary1000 (n : ℕ) (he : Even n) (hl : 4 ≤ n) (hu : n ≤ 1000) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  by_cases h : n ≤ 200
  · exact binary200 n he hl h
  by_cases h0 : n ≤ 300
  · exact table0 n he (by omega) h0
  by_cases h1 : n ≤ 400
  · exact table1 n he (by omega) h1
  by_cases h2 : n ≤ 500
  · exact table2 n he (by omega) h2
  by_cases h3 : n ≤ 600
  · exact table3 n he (by omega) h3
  by_cases h4 : n ≤ 700
  · exact table4 n he (by omega) h4
  by_cases h5 : n ≤ 800
  · exact table5 n he (by omega) h5
  by_cases h6 : n ≤ 900
  · exact table6 n he (by omega) h6
  exact table7 n he (by omega) hu

end GoldbachCertificates
