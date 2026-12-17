"""Finite test of the square shifts in A393024.R1.H3."""


def hits(limit):
    """Bit i records a legal cubic-or-higher prefix of sum i, up to limit."""
    assert limit >= 8
    by_exp = [0] * limit.bit_length()
    mask = (1 << (limit + 1)) - 1
    base = 2
    while base**3 <= limit:
        # Either omit 1 or prepend it with exponent one higher than the rest.
        larger = 3
        for exponent in range(len(by_exp) - 1, 2, -1):
            old = by_exp[exponent]
            power = base**exponent
            if power <= limit:
                by_exp[exponent] |= (larger << power) & mask
            # Only rows predating this base may supply a shorter exponent.
            larger |= old
        base += 1
    return (larger | by_exp[3]).to_bytes(limit // 8 + 1, "little")


def worst(bound):
    """Return maximum least shift and its first witness (q,r)."""
    assert bound >= 64
    table = hits(66 * bound)
    best = (-1, 0, 0)
    for q in range(64, bound + 1):
        need = (1 << (2 * q + 1)) - 1
        for h in range(33):
            if not need:
                break
            if h > best[0]:
                best = (h, q, (need & -need).bit_length() - 1)
            offset, shift = divmod(h * (2 * q - h), 8)
            chunk = table[offset : offset + (2 * q + shift) // 8 + 1]
            need &= ~(int.from_bytes(chunk, "little") >> shift)
        if need:
            raise ValueError((q, (need & -need).bit_length() - 1))
    return best


if __name__ == "__main__":
    print(worst(50000))
