# A276830 R1.H1 numerical cover

[screen_cover.py](screen_cover.py) generates a numerical witness cover for indices 2 through 100,000. It selects 49 square roots and 10,277 remainders. There is one representation at each of the 17 listed exceptions and there are at least two at every other index in the range.

The first two output lines list the square roots and the small prime factors. The remaining lines encode one three-byte big-endian record per remainder in base64. The high 17 bits give the remainder. The low seven bits are 0 for remainder 1, 1 for a prime remainder, or a zero-based index into the second line plus 2 for a semiprime. The decoded records contain 30,831 bytes. The entire text output is 41,924 bytes with SHA-256 `600716f8a6923616ba597f4f3f08e48d0e963fa45c512137d13973cc612b3beb`.

The script verifies the two-factor bound by trial division and checks the cover by shifting the remainder bitset once for each selected square. A bit enters the double-coverage set only when it was covered by a previous square and appears under the current square. Lean implementation and checker measurements remain pending.
