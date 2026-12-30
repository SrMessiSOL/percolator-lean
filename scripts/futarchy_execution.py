"""Build unsigned Solana messages for Futarchy and the original Incentives ABI.

Use explicit trusted program IDs and the original distributor. The program checks
proposal ownership, realm, outcome, replay protection and activation on chain.
This module does not submit transactions or accept private keys.
"""

from dataclasses import dataclass

from solders.instruction import AccountMeta, Instruction
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM


ADD_TARGET, SET_WEIGHT, SET_RATE, VETO = range(4)


def _meta(key, *, write=False, sign=False):
    return AccountMeta(key, sign, write)


@dataclass(frozen=True)
class IncentiveChange:
    futarchy: Pubkey
    incentives: Pubkey
    config: Pubkey
    proposal: Pubkey
    data: bytes

    def __post_init__(self):
        if len(self.data) != 144 or self.data[:4] != b"GVRP":
            raise ValueError("Expected the original governance proposal layout")
        if self.data[5] not in (ADD_TARGET, SET_WEIGHT, SET_RATE):
            raise ValueError("Expected an Incentives action")

    def _pda(self, tag, key):
        return Pubkey.find_program_address([tag, bytes(self.config), bytes(key)], self.incentives)[0]

    def _accounts(self):
        return [_meta(self.config, write=True), _meta(self.proposal)]

    def apply_instruction(self, rent_payer: Pubkey) -> Instruction:
        """Schedule the recorded action. The rent payer signs the transaction."""
        kind = self.data[5]
        key = Pubkey.from_bytes(self.data[48:80])
        accounts = self._accounts()
        if kind != ADD_TARGET:
            accounts.append(_meta(self._pda(b"inca", self.proposal), write=True))
        accounts.extend([_meta(rent_payer, write=True, sign=True), _meta(SYSTEM)])
        if kind == ADD_TARGET:
            accounts.extend([_meta(self._pda(b"inct", key), write=True), _meta(key)])
        elif kind == SET_WEIGHT:
            accounts.append(_meta(key, write=True))
        opcode = {ADD_TARGET: 9, SET_WEIGHT: 12, SET_RATE: 4}[kind]
        return Instruction(self.incentives, bytes([opcode]), accounts)

    def veto_message(self, veto: Pubkey, fee_payer: Pubkey, *, rent_payer: Pubkey | None = None) -> Message:
        """Cancel a scheduled change and revoke it atomically. Sign with a fresh blockhash.

        For an added target, use its recorded rent payer, who may differ from the
        fee payer. Incentives checks that account and refunds the rent to it.
        """
        kind = self.data[5]
        key = Pubkey.from_bytes(self.data[48:80])
        accounts = self._accounts()
        if kind == ADD_TARGET:
            if rent_payer is None:
                raise ValueError("Missing original rent payer for added target")
            accounts.extend([_meta(self._pda(b"inct", key), write=True), _meta(rent_payer, write=True)])
        elif kind == SET_WEIGHT:
            accounts.append(_meta(key, write=True))
        opcode = {ADD_TARGET: 11, SET_WEIGHT: 10, SET_RATE: 8}[kind]
        cancel = Instruction(self.futarchy, bytes([1]), [_meta(veto), _meta(self.proposal, write=True)])
        revoke = Instruction(self.incentives, bytes([opcode]), accounts)
        return Message([cancel, revoke], fee_payer)
